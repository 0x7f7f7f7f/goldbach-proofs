import Conjectures.TriangleLogSaving.Rl05.RealReaderBase

noncomputable section
namespace Twist.RL

open Osc Many Finset Filter MeasureTheory
open PrimeRows (X)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l L w : ℝ} {j k : ℤ}

lemma trueWave_ct (j T L : ℝ) (z : ℂ) : Continuous (fun v => trueWave j T (L*v) z) := by
  by_cases hz : z.im = 0
  · simpa only [trueWave,if_pos hz] using piece_ct j T L z
  simp only [trueWave,if_neg hz]
  exact continuous_const

lemma trueDiag_ct (j T L : ℝ) (z : ℂ) : Continuous (fun v => trueDiag j T (L*v) z) := by
  by_cases hz : z.im = 0
  · simpa only [trueDiag,if_pos hz] using diag_ct j T L z
  simp only [trueDiag,if_neg hz]
  exact continuous_const

def meanPairAt (S : Many.Spec K) (T L : ℝ) (j k : ℤ) :=
  sample (fun v => ip (waveAt S T (L*v) j) (waveAt S T (L*v) k))
def meanDiagAt (S : Many.Spec K) (T L : ℝ) (j : ℤ) :=
  sample (fun v => ev (diagAt S T (L*v) j))
def localPairAt (S : Many.Spec K) (T L : ℝ) (j k : ℤ) (x : X K) :=
  sample (fun v => waveAt S T (L*v) j x * conj (waveAt S T (L*v) k x))
def localDiagAt (S : Many.Spec K) (T L : ℝ) (j : ℤ) (x : X K) :=
  sample (fun v => diagAt S T (L*v) j x)

lemma pairAt_ct (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (L : ℝ) (x : X K) :
    Continuous (fun v => waveAt S T (L*v) j x * conj (waveAt S T (L*v) k x)) :=
  (read_ct (h.bench hj) (trueWave_ct j T L) x).mul
    (continuous_star.comp (read_ct (h.bench hk) (trueWave_ct k T L) x))

lemma pairAt_mom (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (hw : 2 ≤ w) : Mom (law K) 2 (paired (waveAt S T w j) (waveAt S T w k)) (b.w 6) :=
  ((wave_mom h hj hw).mul_one (wave_mom h hk hw).conj).weak (b.prod _ _).le

lemma pairAt_wall (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (hw : 2 ≤ w) (x : X K) :
    ‖waveAt S T w j x * conj (waveAt S T w k x)‖ ≤ (10^12*10^12)*(wall S j x*wall S k x) := by
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (wave_wall h hj hw x) (wave_wall h hk hw x)
    (norm_nonneg _) ((norm_nonneg _).trans (wave_wall h hj hw x))).trans_eq (mul_mul_mul_comm ..)

lemma pairAt_cont (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) :
    ContinuousOn (fun v => ip (waveAt S T (L*v) j) (waveAt S T (L*v) k)) (Set.Icc 1 2) := by
  apply continuousOn_of_dominated (F := fun v =>
      paired (waveAt S T (L*v) j) (waveAt S T (L*v) k))
    (fun v hv => (pairAt_mom h hj hk (p.high hv)).meas) _
    ((wall_price h hj hk).int.const_mul ((10:ℝ)^12*10^12))
  · exact Eventually.of_forall fun x => (pairAt_ct h hj hk L x).continuousOn
  exact fun v hv => Eventually.of_forall (pairAt_wall h hj hk (p.high hv))

lemma diagAt_cont (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L) :
    ContinuousOn (fun v => ev (diagAt S T (L*v) j)) (Set.Icc 1 2) := by
  apply continuousOn_of_dominated (F := fun v => diagAt S T (L*v) j)
    (fun v hv => (diag_mom h hj (p.high hv)).meas) _
    ((h.bench hj).count.to_norm.int.const_mul ((10:ℝ)^12))
  · exact Eventually.of_forall fun x => (read_ct (h.bench hj) (trueDiag_ct j T L) x).continuousOn
  exact fun v hv => Eventually.of_forall (diag_wall h hj (p.high hv))

lemma pair_average (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T)
    (p : Pulse b L) :
    meanPairAt S T L j k = ev (localPairAt S T L j k) ∧
      Integrable (localPairAt S T L j k) (law K) :=
  feel_swap (H := fun v => paired (waveAt S T (L*v) j) (waveAt S T (L*v) k))
    (pairAt_ct h hj hk L) (fun v hv => (pairAt_mom h hj hk (p.high hv)).meas)
    ((wall_price h hj hk).int.const_mul ((10:ℝ)^12*10^12))
    (fun v hv => pairAt_wall h hj hk (p.high hv))

lemma diag_average (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L) :
    meanDiagAt S T L j = ev (localDiagAt S T L j) ∧ Integrable (localDiagAt S T L j) (law K) :=
  feel_swap (H := fun v => diagAt S T (L*v) j)
    (read_ct (h.bench hj) (trueDiag_ct j T L))
    (fun v hv => (diag_mom h hj (p.high hv)).meas)
    ((h.bench hj).count.to_norm.int.const_mul ((10:ℝ)^12))
    (fun v hv => diag_wall h hj (p.high hv))

def rowMean (S : Many.Spec K) (T L : ℝ) (j : ℤ) (v : ℝ) :=
  (∑ k ∈ indices T, ip (waveAt S T (L*v) j) (waveAt S T (L*v) k)) -
    ev (diagAt S T (L*v) j)

lemma rowMean_ct (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L) :
    ContinuousOn (rowMean S T L j) (Set.Icc 1 2) :=
  (continuousOn_finsetSum _ fun _ hk => pairAt_cont h hj hk p).sub (diagAt_cont h hj p)

lemma row_int (h : Many.Hall S b T l) (hj : j ∈ indices T) (hw : 2 ≤ w) :
    Integrable (rowAt S T w j) (law K) :=
  ((integrable_finsetSum (indices T) fun _ hk =>
    (pairAt_mom h hj hk hw).int).sub' (diag_mom h hj hw).int).re

lemma full_int (h : Many.Hall S b T l) (hw : 2 ≤ w) :
    Integrable (fullAt S T w) (law K) :=
  integrable_finsetSum (indices T) fun _ hj => row_int h hj hw

lemma rowMean_re (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L)
    {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2) :
    (∫ x, rowAt S T (L*v) j x ∂law K) = (rowMean S T L j v).re := by
  have hm (k) (hk : k ∈ indices T) := (pairAt_mom h hj hk (p.high hv)).int
  have hn := (diag_mom h hj (p.high hv)).int
  have hu := integral_re ((integrable_finsetSum _ hm).sub' hn)
  rw [integral_sub (integrable_finsetSum _ hm) hn,integral_finsetSum _ hm] at hu
  exact hu

lemma rowMean_sample (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L) :
    sample (rowMean S T L j) =
      (∑ k ∈ indices T, meanPairAt S T L j k) - meanDiagAt S T L j := by
  let f (k : ℤ) (v : ℝ) := ip (waveAt S T (L*v) j) (waveAt S T (L*v) k)
  have hm (k : ℤ) (hk : k ∈ indices T) : ContinuousOn (f k) (Set.Icc 1 2) :=
    pairAt_cont h hj hk p
  rw [← show sample (fun v => ∑ k ∈ indices T, f k v) = ∑ k ∈ indices T, meanPairAt S T L j k
    from sample_sum (indices T) f hm]
  unfold sample rowMean meanDiagAt
  simp_rw [mul_sub]
  exact integral_sub (sample_int_on (continuousOn_finsetSum _ hm))
    (sample_int_on (diagAt_cont h hj p))

lemma bump_off {v : ℝ} (hv : v ∉ Set.Icc (1:ℝ) 2) : bump v = 0 := by
  have hf : feel v = 0 := by simpa using feel_off v hv (h := 0) le_rfl (by norm_num)
  exact Complex.ofReal_eq_zero.mp hf

lemma avgRow_eq (h : Many.Hall S b T l) (hj : j ∈ indices T) (p : Pulse b L) :
    avgRow S T L j = ((∑ k ∈ indices T, meanPairAt S T L j k) - meanDiagAt S T L j).re := by
  rw [← rowMean_sample h hj p,avgRow,sample]
  refine Eq.trans ?_ (integral_re (sample_int_on (rowMean_ct h hj p)))
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change bump v * (∫ x, rowAt S T (L*v) j x ∂law K) = (feel v * rowMean S T L j v).re
  rw [feel,Complex.re_ofReal_mul]
  by_cases hv : v ∈ Set.Icc (1:ℝ) 2
  · rw [rowMean_re h hj p hv]
  simp [bump_off hv]

end Twist.RL
end
