import Conjectures.TriangleLogSaving.Rl05.RealReaderMean

noncomputable section
namespace Twist.RL

open Osc Many MeasureTheory Finset Filter
open PrimeRows (X)
open scoped Classical

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l L : ℝ} {j : ℤ}

def realRevenue (S : Many.Spec K) (T L v : ℝ) :=
  ∫ x, fullAt S T (L * pin v) x ∂law K

lemma realRevenue_eq (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ) :
    realRevenue S T L v = (∑ j ∈ indices T, rowMean S T L j (pin v)).re := by
  unfold realRevenue fullAt
  rw [integral_finsetSum _ (fun _ hj => row_int h hj (p.high (pin_in v))),Complex.re_sum]
  exact sum_congr rfl fun _ hj => rowMean_re h hj p (pin_in v)

lemma realRevenue_ct (h : Many.Hall S b T l) (p : Pulse b L) :
    Continuous (realRevenue S T L) := by
  rw [funext (realRevenue_eq h p)]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun _ hj =>
    (rowMean_ct h hj p).comp_continuous pin_ct pin_in)

lemma realRevenue_rehold (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ) (x : X K) :
    realRevenue (S.rehold x) T L v = ∫ y, realCharge S.unheld T (L * pin v) 0 0
      (renew (axes S.g.Q K) x y) ∂law K := by
  simp_rw [realRevenue,real_rehold,
    realCharge_eq ((retune h p (pin_in v)).rehold x) (zero_clear _ _)]

lemma realRevenue_int (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ) :
    Integrable (fun x => realRevenue (S.rehold x) T L v) (law K) := by
  rw [funext (realRevenue_rehold h p v)]
  exact ((renew_mp (axes S.g.Q K)).integrable_comp_of_integrable
    (real_raw_int (retune h p (pin_in v)) 0 0)).integral_prod_left

lemma realRevenue_bound (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ) :
    |realRevenue S T L v| ≤ b.w 4800020 := by
  have ht := retune h p (pin_in v)
  have hh := real_bound ht ht.venue 0 0
  rw [realCharge_eq ht (zero_clear _ _)] at hh
  exact hh

lemma sum_avgRow (h : Many.Hall S b T l) (p : Pulse b L) :
    (∑ j ∈ indices T, avgRow S T L j) = ∫ v, bump v * realRevenue S T L v := by
  let F (v : ℝ) := ∑ j ∈ indices T, rowMean S T L j v
  have hf : ContinuousOn F (Set.Icc 1 2) :=
    continuousOn_finsetSum _ fun _ hj => rowMean_ct h hj p
  have he : (∑ j ∈ indices T, avgRow S T L j) = (sample F).re := by
    unfold F
    rw [sample_sum _ (rowMean S T L) (fun _ hj => rowMean_ct h hj p),Complex.re_sum]
    exact sum_congr rfl fun j hj => by rw [avgRow_eq h hj p,rowMean_sample h hj p]
  rw [he,sample]
  refine (integral_re (sample_int_on hf)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change (feel v * F v).re = bump v * realRevenue S T L v
  rw [feel,Complex.re_ofReal_mul]
  by_cases hv : v ∈ Set.Icc (1:ℝ) 2
  · rw [realRevenue_eq h p v,pin_eq hv]
  simp [bump_off hv]

lemma real_process (h : Many.Hall S b T l) (p : Pulse b L) :
    Integrable (fun x => ∑ j ∈ indices T, avgRow (S.rehold x) T L j) (law K) ∧
    Integrable (total S T L) ∧
    (∫ v, total S T L v) = ∫ x, ∑ j ∈ indices T, avgRow (S.rehold x) T L j ∂law K := by
  have he : total S T L = fun v => bump v * ∫ x, realRevenue (S.rehold x) T L v ∂law K := by
    funext v
    by_cases hv : v ∈ Set.Icc (1:ℝ) 2
    · simp only [total,realRevenue,pin_eq hv]
    simp [total,bump_off hv]
  have hu : (fun x => ∑ j ∈ indices T, avgRow (S.rehold x) T L j) =
      fun x => ∫ v, bump v * realRevenue (S.rehold x) T L v :=
    funext fun x => sum_avgRow (h.rehold x) p
  have hh := channel (H := fun v x => realRevenue (S.rehold x) T L v)
    (fun x => realRevenue_ct (h.rehold x) p) (realRevenue_int h p)
    (fun v x => realRevenue_bound (h.rehold x) p v)
  rw [he,hu]
  exact ⟨hh.1,hh.2.1,hh.2.2.symm⟩

lemma total_integral (h : Many.Hall S b T l) (R : Ruler b) :
    Integrable (total S T R.L) ∧
    (∫ v, total S T R.L v) = ∫ x, ∑ k ∈ indices T, avgRow (S.rehold x) T R.L k ∂law K :=
  (real_process h R.pulse).2

end Twist.RL
end
