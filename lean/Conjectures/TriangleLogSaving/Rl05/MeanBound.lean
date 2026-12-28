import Conjectures.TriangleLogSaving.Rl05.MeanProject

/- Use the uniform lower bound on the amplitude in place of a decomposition
   into ranks. Compare the correlation expansion in Am15.Z20Remote and Z21AllMean. -/
noncomputable section
namespace Twist.RL
open Osc Many MeasureTheory Finset
open PrimeRows (X)
open scoped Classical ComplexConjugate
variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l L : ℝ} {j k : ℤ}

private lemma near_count (T : ℝ) (j : ℤ) {d : ℝ} (hd : 0 ≤ d) :
    (((indices T).filter (fun k => distAt j k < d)).card:ℝ) ≤ 2*d+1 := by
  apply card_diam (mul_nonneg zero_le_two hd)
  intro i hi k hk
  have hi' : |(i:ℝ)-j| < d := (mem_filter.mp hi).2
  have hk' : |(k:ℝ)-j| < d := (mem_filter.mp hk).2
  rw [abs_sub_comm (k:ℝ)] at hk'
  exact (abs_sub_le (i:ℝ) j k).trans (by linarith)

lemma near_indices (b : Base) (T : ℝ) (j : ℤ) :
    (((indices T).filter (fun k => distAt j k < b.w 1100000)).card:ℝ) ≤ b.w 1100002 :=
  (near_count T j (b.nn 1100000)).trans (b.add_le
    (b.mul_le b.w2 le_rfl (b.nn 1100000) (k := 1100001) (by decide)) b.w0.ge
    (by decide) (by decide))

def flatPair (S : Many.Spec K) (T l L : ℝ) (j k : ℤ) :=
  S.correlation j k (flatWave j T l L) (flatWave k T l L)

lemma flat_pair_row (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (hS : ∀ j, Pointwise S b j) (hj : j ∈ indices T) :
    ‖∑ k ∈ indices T, flatPair S T l L j k‖ ≤ b.w 1300500 := by
  rw [← sum_filter_add_sum_filter_not (indices T) (fun k => distAt j k < b.w 1100000)]
  apply b.lift_add (i := 1100010) (j := 1300450) _ _ (by decide) (by decide)
  · apply b.sum_norm (near_indices b T j) (j := 7) _ (by decide)
    exact fun _ hk => (h.bench hj).corr_size (h.bench (mem_filter.mp hk).1)
      (weigh_wave _ h.large hl ha) (weigh_wave _ h.large hl ha)
  refine b.sum_norm ((Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans h.count)
    (j := 410-1100000-min 1100000 0) ?_ (by decide)
  intro k hk
  obtain ⟨hk',hd⟩ := mem_filter.mp hk
  have hfar : Many.Apart b K j k 1200035 1200035 1100000 :=
    ⟨by decide,by decide,le_of_not_gt hd,h.diff hj hk'⟩
  exact (h.bench hj).far (h.bench hk') (weigh_wave _ h.large hl ha)
    (weigh_wave _ h.large hl ha) h.cap (hS j).mid (hS k).mid hfar (.inl rfl)

lemma flat_pair_eq (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L) :
    (∑ j ∈ indices T, ∑ k ∈ indices T, flatPair S T l L j k) =
      avgSq (flatSumWave S T l L) - avgSq (flatSumMean S T l L) := by
  have hw := avgSq_sum (s := indices T) (fun _ hj => flat_wave_mom h hl ha hj)
  have hm := avgSq_sum (s := indices T) (fun _ hj => flat_mean_mom h hl ha hj)
  unfold flatSumWave flatSumMean
  rw [hw,hm]
  simp only [flatPair,Many.Spec.correlation,Osc.corr,sum_sub_distrib]
  rfl

lemma flat_wave_mean_square (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (hS : ∀ j, Pointwise S b j) :
    ‖avgSq (flatSumWave S T l L)‖ ≤ b.w 3701000 := by
  have hc := b.sum_norm h.count (fun _ hj => flat_pair_row h hl ha hS hj)
    (k := 3700900) (by decide)
  rw [flat_pair_eq h hl ha] at hc
  have hm := (flat_all_mean h hl ha hS).avgSq.trans_eq (b.pow _ 2)
  exact (norm_le_norm_sub_add _ _).trans (b.add_le hc hm (by decide) (by decide))

lemma flat_score (S : Many.Spec K) (T l L : ℝ) :
    flatFullAt S T l L = Osc.score (flatSumWave S T l L) (flatSumDiag S T l L) := by
  funext x
  unfold flatFullAt flatRowAt Osc.score flatSumWave flatSumDiag
  rw [← Complex.re_sum,sum_sub_distrib]
  simp_rw [← mul_sum,← sum_mul,← map_sum]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.sub_re,Complex.ofReal_re]

lemma flat_full_int (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L) :
    Integrable (flatFullAt S T l L) (law K) := by
  rw [flat_score]
  exact score_int (flat_waves h hl ha).short (flat_diags h hl ha)

lemma flat_bound (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (hS : ∀ j, Pointwise S b j) :
    |∫ x, flatFullAt S T l L x ∂law K| ≤ b.w 3800000 := by
  rw [flat_score,score_ev (flat_waves h hl ha).short (flat_diags h hl ha)]
  exact (Complex.abs_re_le_norm _).trans (b.lift_sub (flat_wave_mean_square h hl ha hS)
    (flat_diags h hl ha).mean (by decide) (by decide))

lemma resize_hall (h : Many.Hall S b T l) (hL : 2 ≤ L) (hc : L ≤ b.w 3000000) :
    Many.Hall S b T L :=
  {h with freq := hL, cap := hc}

lemma narrow_hall (h : Many.Hall S b T l) :
    Many.Hall S b T (b.w 2900000) :=
  resize_hall h (b.w2.trans (b.le (by decide : (1:ℤ) ≤ 2900000))) (b.le (by decide))

lemma narrow_freq (R : Ruler b) {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2) :
    R.L*v ≤ b.w 2900000 :=
  b.mul_le R.rate.le (hv.2.trans b.w2) (zero_le_one.trans hv.1) (by decide)

lemma flat_freq_bound (h : Many.Hall S b T l) (hS : ∀ j, Pointwise S b j)
    (R : Ruler b) {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |∫ x, flatFullAt S T (R.L*v) (b.w 2900000) x ∂law K| ≤ b.w 3800000 :=
  flat_bound (narrow_hall h) (R.pulse.high hv) (narrow_freq R hv) hS

end Twist.RL
end
