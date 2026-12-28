import Conjectures.TriangleLogSaving.Rl05.MeanMotion

/- Am15.Z20Remote applies to a window with cutoff L and oscillation l.
   Both translates have a trace over the very same slab. -/
noncomputable section
namespace Twist.RL
open Osc Many MeasureTheory Finset Filter
open PrimeRows (X)
open scoped Classical ComplexConjugate
variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l L t : ℝ} {j : ℤ}

def flatWindow (T l L : ℝ) (z : ℂ) := (bell (z.re/T):ℂ)*cut (L*z.im)*tone l z
def flatMeanAt (S : Many.Spec K) (T l L : ℝ) (j : ℤ) := S.mean j (flatWave j T l L)
def flatSumMean (S : Many.Spec K) (T l L : ℝ) (x : X K) :=
  ∑ j ∈ indices T, flatMeanAt S T l L j x
def flatSumWave (S : Many.Spec K) (T l L : ℝ) (x : X K) :=
  ∑ j ∈ indices T, flatWaveAt S T l L j x
def flatSumDiag (S : Many.Spec K) (T l L : ℝ) (x : X K) :=
  ∑ j ∈ indices T, flatDiagAt S T l L j x
def flatAlt (S : Many.Spec K) (T l L : ℝ) (x : X K) :=
  ∑ j ∈ indices T, S.reader (j+halfStep l) (flatWave (j+halfStep l) T l L) x

lemma flat_window_off {z : ℂ} (ht : 1 ≤ T) (hL : 2 ≤ L) (hz : z ∉ slab T L) :
    flatWindow T l L z = 0 := by
  rw [slab_mem ht hL,not_and_or] at hz
  rcases hz with h|h
  · have hp := zero_lt_one.trans_le ht
    have hh : 1 ≤ |z.re/T| := by
      rw [abs_div,abs_of_pos hp,le_div_iff₀ hp,one_mul];exact le_of_not_ge h
    simp [flatWindow,bell_off hh]
  have he : 2 ≤ |L*z.im| := le_of_not_ge h
  simp [flatWindow,cut_off he]

lemma flat_trace (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (ht : |t| ≤ 2) (x : X K) :
    (∑ i ∈ indices T, S.reader (i+t) (flatWave (i+t) T l L) x) =
      trace (S.bright x) (flatWindow T l L) (h.slab_finite x).toFinset := by
  have he (j : ℝ) : flatWave j T l L = fun z => (bell (z.re-j):ℂ)*flatWindow T l L z := by
    funext z
    unfold flatWave flat flatWindow
    ring
  simp_rw [he]
  exact h.trace_sum ht (fun _ hz => flat_window_off h.large h.freq hz)
    (fun j => (he j) ▸ weigh_wave j h.large hl ha) x

lemma flat_trace_eq (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L) (x : X K) :
    flatSumWave S T l L x =
      trace (S.bright x) (flatWindow T l L) (h.slab_finite x).toFinset := by
  simpa only [add_zero] using! flat_trace h hl ha (t := 0) (by norm_num) x

lemma flat_alt_eq (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L) :
    flatAlt S T l L = flatSumWave S T l L :=
  funext fun x => (flat_trace h hl ha (half_le hl) x).trans (flat_trace_eq h hl ha x).symm

lemma flat_wave_mom (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (hj : j ∈ indices T) : Mom (law K) 4 (flatWaveAt S T l L j) (b.w 3) :=
  (h.bench hj).reader (weigh_wave _ h.large hl ha)

lemma flat_mean_mom (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (hj : j ∈ indices T) : Mom (law K) 4 (flatMeanAt S T l L j) (b.w 3) :=
  (h.bench hj).mean (weigh_wave _ h.large hl ha)

lemma flat_diag_mom (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (hj : j ∈ indices T) : Mom (law K) 4 (flatDiagAt S T l L j) (b.w 3) :=
  (h.bench hj).reader (weigh_diag _ h.large hl ha)

lemma flat_waves (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L) :
    Mom (law K) 4 (flatSumWave S T l L) (b.w 2400005) :=
  b.rows (by decide) h.count (fun _ hj => flat_wave_mom h hl ha hj) le_rfl

lemma flat_diags (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L) :
    Mom (law K) 4 (flatSumDiag S T l L) (b.w 2400005) :=
  b.rows (by decide) h.count (fun _ hj => flat_diag_mom h hl ha hj) le_rfl

lemma flat_align_eq (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L) :
    (fun x => ∑ j ∈ indices T, flatAlign S j T l L x) =ᵐ[law K]
      fun x => flatSumMean S T l L x + flatSumMean S T l L x := by
  have hu := project_sum S.g.body (fun _ hj => flat_wave_mom h hl ha hj)
  have hv := project_sum (s := indices T)
    (F := fun j : ℤ => S.reader (j+halfStep l) (flatWave (j+halfStep l) T l L))
    S.g.body (fun i hj => (h.atCell i hj _ (half_le hl)).reader (weigh_wave _ h.large hl ha))
  change project S.g.body (flatAlt S T l L) =ᵐ[law K] _ at hv
  rw [flat_alt_eq h hl ha] at hv
  filter_upwards [hv.symm.trans hu] with x hx
  unfold flatAlign
  rw [sum_add_distrib]
  exact congrArg (flatSumMean S T l L x + ·) hx

lemma flat_all_mean (h : Many.Hall S b T L) (hl : 2 ≤ l) (ha : l ≤ L)
    (hS : ∀ j, Pointwise S b j) : Mom (law K) 2 (flatSumMean S T l L) (b.w 1450000) := by
  have hh := b.rows (by decide : 1 ≤ 2) h.count
    (fun i hi => flat_align_small (h.bench hi) (h.atCell i hi _ (half_le hl))
      h.large hl ha h.low h.cap (hS i) (hS _)) (k := 1450000) (by decide)
  exact (hh.eq_ae (flat_align_eq h hl ha)).halve

end Twist.RL
end
