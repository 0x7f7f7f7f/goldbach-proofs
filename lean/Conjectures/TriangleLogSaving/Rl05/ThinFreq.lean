import Conjectures.TriangleLogSaving.Rl05.ThinCost

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory Filter
open PrimeRows (X)
open scoped Classical ComplexConjugate
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j k : ℤ} {l T L w : ℝ} {x : X K}

private lemma reader_small (h : Many.Bench S b j) (hx : wall S j x ≤ b.w 6)
    {f : ℂ → ℂ} (hf : Weigh j L f) : ‖S.reader j f x‖ ≤ b.w 7 :=
  (h.cell.table.dominated (by positivity : (0:ℝ) ≤ 10^12)
    (fun z _ => hf.dom z) x).trans
    (b.mul_le (h.fund.num (by norm_num)) hx (norm_nonneg _) le_rfl)

private lemma wave_small (h : Many.Hall S b T l) (hj : j ∈ indices T)
    (hw : 2 ≤ w) (hx : wall S j x ≤ b.w 6) : ‖waveAt S T w j x‖ ≤ b.w 7 :=
  (wave_wall h hj hw x).trans
    (b.mul_le (h.fund.num (by norm_num)) hx (norm_nonneg _) le_rfl)

private lemma small_pair {u v : ℂ} (hu : ‖u‖ ≤ b.w 7) (hv : ‖v‖ ≤ b.w 7) :
    ‖u*conj v‖ ≤ b.w 14 :=
  b.lift_mul hu ((Complex.norm_conj _).trans_le hv) le_rfl

lemma thin_diag_cost (h : Many.Hall S b T l) (hS : ∀ j, Pointwise S b j)
    (hj : j ∈ indices T) (R : Ruler b) (hw : 2 ≤ w) (ha : w ≤ b.w 2900000) :
    ‖ev (diagAt S T w j) - ev (flatDiagAt S T w (b.w 2900000) j)‖ ≤ b.w (-1500000) := by
  have hb := h.bench hj
  refine strip_transfer ((thin hb (hS _) R).weak (by decide)) ((wall_safe hb).weak (by decide))
    ((diag_mom h hj hw).short.weak (b.le (by decide)))
    ((flat_diag_mom (narrow_hall h) hw ha hj).short.weak (b.le (by decide)))
    (fun _ hx => strip_diag h hj hx hw ha) ?_
  intro x hx
  have hu := (diag_wall h hj hw x).trans
    (b.mul_le (h.fund.num (by norm_num)) hx (norm_nonneg _) (k := 7) le_rfl)
  exact b.lift_sub hu (reader_small hb hx (weigh_diag _ h.large hw ha)) (by decide) (by decide)

lemma thin_pair_cost (h : Many.Hall S b T l) (hS : ∀ j, Pointwise S b j)
    (hj : j ∈ indices T) (hk : k ∈ indices T) (R : Ruler b)
    (hw : 2 ≤ w) (ha : w ≤ b.w 2900000) :
    ‖ip (waveAt S T w j) (waveAt S T w k) -
      ip (flatWaveAt S T w (b.w 2900000) j) (flatWaveAt S T w (b.w 2900000) k)‖ ≤
        b.w (-1500000) := by
  have hp := (thin (h.bench hj) (hS _) R).both (thin (h.bench hk) (hS _) R)
    (k := -1598999) (by decide) (by decide)
  have hq := (wall_safe (h.bench hj)).both (wall_safe (h.bench hk))
    (k := -8999999) (by decide) (by decide)
  have hf {i : ℤ} (hi : i ∈ indices T) := flat_wave_mom (narrow_hall h) hw ha hi
  refine strip_transfer hp hq (pairAt_mom h hj hk hw)
    (((hf hj).mul_one (hf hk).conj).weak (b.prod _ _).le) ?_ ?_
  · rintro x ⟨hx,hy⟩
    rw [paired,paired,strip_wave h hj hx hw ha,strip_wave h hk hy hw ha]
  rintro x ⟨hx,hy⟩
  exact b.lift_sub (small_pair (wave_small h hj hw hx) (wave_small h hk hw hy))
    (small_pair (reader_small (h.bench hj) hx (weigh_wave _ h.large hw ha))
      (reader_small (h.bench hk) hy (weigh_wave _ h.large hw ha))) (by decide) (by decide)

lemma flat_pair_mom (h : Many.Hall S b T L) (hw : 2 ≤ w) (ha : w ≤ L)
    (hj : j ∈ indices T) (hk : k ∈ indices T) :
    Mom (law K) 2 (paired (flatWaveAt S T w L j) (flatWaveAt S T w L k)) (b.w 6) :=
  ((flat_wave_mom h hw ha hj).mul_one (flat_wave_mom h hw ha hk).conj).weak (b.prod _ _).le

lemma flat_row_int (h : Many.Hall S b T L) (hw : 2 ≤ w) (ha : w ≤ L)
    (hj : j ∈ indices T) : Integrable (flatRowAt S T w L j) (law K) :=
  ((integrable_finsetSum (indices T) fun _ hk =>
    (flat_pair_mom h hw ha hj hk).int).sub' (flat_diag_mom h hw ha hj).int).re

lemma flat_row_re (h : Many.Hall S b T L) (hw : 2 ≤ w) (ha : w ≤ L)
    (hj : j ∈ indices T) :
    (∫ x, flatRowAt S T w L j x ∂law K) =
      ((∑ k ∈ indices T, ip (flatWaveAt S T w L j) (flatWaveAt S T w L k)) -
        ev (flatDiagAt S T w L j)).re := by
  have hm (k) (hk : k ∈ indices T) := (flat_pair_mom h hw ha hj hk).int
  have hn := (flat_diag_mom h hw ha hj).int
  have hu := integral_re ((integrable_finsetSum _ hm).sub' hn)
  rw [integral_sub (integrable_finsetSum _ hm) hn,integral_finsetSum _ hm] at hu
  exact hu

lemma freq_delta (h : Many.Hall S b T l) (hS : ∀ j, Pointwise S b j)
    (hj : j ∈ indices T) (R : Ruler b) {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |(∫ x, rowAt S T (R.L*v) j x ∂law K) -
      ∫ x, flatRowAt S T (R.L*v) (b.w 2900000) j x ∂law K| ≤ b.w 900010 := by
  have hw := R.pulse.high hv
  have ha := narrow_freq R hv
  rw [rowMean_re h hj R.pulse hv,flat_row_re (narrow_hall h) hw ha hj,rowMean,
    ← Complex.sub_re,sub_sub_sub_comm,← sum_sub_distrib]
  exact (Complex.abs_re_le_norm _).trans (b.lift_sub
    (b.sum_norm h.count (fun _ hk => thin_pair_cost h hS hj hk R hw ha) (k := 900005) (by decide))
    (thin_diag_cost h hS hj R hw ha) (by decide) (by decide))

lemma freq_bound (h : Many.Hall S b T l) (hS : ∀ j, Pointwise S b j)
    (R : Ruler b) {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |∫ x, fullAt S T (R.L*v) x ∂law K| ≤ b.w 3850000 := by
  have hw := R.pulse.high hv
  have ha := narrow_freq R hv
  have htri (u y : ℝ) : |u| ≤ |u-y|+|y| := by simpa using abs_sub_le u y 0
  apply (htri _ (∫ x, flatFullAt S T (R.L*v) (b.w 2900000) x ∂law K)).trans
  refine b.add_le ?_ (flat_freq_bound h hS R hv) (i := 3300050) (by decide) (by decide)
  unfold fullAt flatFullAt
  rw [integral_finsetSum _ (fun _ hj => row_int h hj hw),
    integral_finsetSum _ (fun _ hj => flat_row_int (narrow_hall h) hw ha hj),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    (b.sum_bound h.count (fun _ hj => freq_delta h hS hj R hv) (by decide))

end Twist.RL
end
