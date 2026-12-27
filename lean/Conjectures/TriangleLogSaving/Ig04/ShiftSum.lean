import Conjectures.TriangleLogSaving.Ig04.ShiftLayers
import Conjectures.TriangleLogSaving.Ig04.ShiftLine

noncomputable section
namespace Ig04Core.Mell
open MeasureTheory Complex Finset Filter GoldbachR581 Shape Weave
open scoped Topology

variable {T a c : ℝ} {r z : ℂ} {K j N : ℕ}

lemma block_pos (hK : Strong K) : 0 ≤ blockL K := by
  have h : (1 : ℝ) ≤ blockL K := by simpa [ledge] using hK.ledge_ge 1
  exact zero_le_one.trans h

lemma right_pos (hp : Spectrum T a c z) : 0 < a := by linarith only [hp.ha,hp.hs]

def piece (T a : ℝ) (r : ℂ) (j : ℕ) (t : ℝ) :=
  -deriv (seedM T) (verticalPoint a t) * (r * seedM T (verticalPoint a t))^j

lemma piece_cont (T a : ℝ) (r : ℂ) (j : ℕ) : Continuous (piece T a r j) :=
  (slope_cont T a).neg.mul
    ((continuous_const.mul ((seed_diff T).continuous.comp (line_cont a))).pow j)

lemma piece_norm (T a : ℝ) (hr : ‖r‖ = 1) (j : ℕ) (t : ℝ) :
    ‖piece T a r j t‖ ≤
      ‖deriv (seedM T) (verticalPoint a t)‖ * ‖seedM T (a : ℂ)‖ ^ j := by
  rw [piece, norm_mul, norm_neg, norm_pow, norm_mul, hr, one_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (seed_vert T a t) _) (norm_nonneg _)

lemma piece_int (hT : 0 ≤ T) (ha : 0 < a) (hr : ‖r‖ = 1) (j : ℕ) :
    Integrable (piece T a r j) :=
  ((slope_int hT ha).norm.mul_const _).mono' (piece_cont ..).aestronglyMeasurable
    (Eventually.of_forall (piece_norm T a hr j))

lemma row_formula (hK : Strong K) (hS : sizeW K = scaled (blockL K))
    (ha : 0 < a) (_hr : ‖r‖ = 1) (j N : ℕ) :
    r ^ j * (rowTerm K (j+1) N : ℂ) =
      rate * ∫ t, piece (blockL K) a r j t * edge (Real.log N) (verticalPoint a t) := by
  have hh := density_cont (hK.layer_smooth (show 1 ≤ j+1 by omega)).int
  have hc : Continuous (moment K (j+1)) := continuous_id.mul hh
  have hk : HasCompactSupport (moment K (j+1)) :=
    (layer_compact hK (show 1 ≤ j+1 by omega)).mul_left
  have he (t : ℝ) : laplaceTransform (moment K (j+1)) (-verticalPoint a t) =
      piece (blockL K) a 1 j t := by
    rw [moment_transform hK hS, piece, one_mul]
  have h := cumulative ha hc hk (piece_int (block_pos hK) ha (norm_one : ‖(1:ℂ)‖ = 1) j)
    (piece_cont ..) he (Real.log N)
  change (rowTerm K (j+1) N : ℂ) = _ at h
  rw [h, mul_left_comm (r ^ j) rate, ← integral_const_mul]
  congr 2
  ext t : 1
  simp only [piece, one_mul, mul_pow]
  ring

/-- Absolute domination on the right edge permits termwise inversion. -/
lemma integral_series (hT : 0 ≤ T) (hp : Spectrum T a c z) (hr : ‖r‖ = 1) (x : ℝ) :
    HasSum (fun j : ℕ => rate * ∫ t, piece T a r j t * edge x (verticalPoint a t))
      (integralJ T a x r) := by
  have ha := right_pos hp
  let D (t : ℝ) := ‖deriv (seedM T) (verticalPoint a t)‖ * (Real.exp (a*x) / a)
  let u := ‖seedM T (a : ℂ)‖
  have hu : 0 ≤ u := norm_nonneg _
  have hu' : u < 1 := hp.small
  have hi : Integrable D := (slope_int hT ha).norm.mul_const _
  unfold integralJ
  apply HasSum.mul_left
  refine hasSum_integral_of_dominated_convergence (fun j t => D t * u ^ j)
    (fun j => ((piece_cont ..).mul (edge_cont ha x)).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro j
    filter_upwards with t
    rw [norm_mul]
    exact (mul_le_mul (piece_norm T a hr j t) (edge_line ha x t)
      (norm_nonneg _) (by positivity)).trans_eq (by unfold D u; ring)
  · filter_upwards with t
    exact (summable_geometric_of_lt_one hu hu').mul_left _
  · simp_rw [tsum_mul_left, tsum_geometric_of_lt_one hu hu']
    exact hi.mul_const _
  · filter_upwards with t
    have h : ‖r * seedM T (verticalPoint a t)‖ < 1 := by
      rw [norm_mul, hr, one_mul]
      exact (seed_vert T a t).trans_lt hp.small
    unfold J piece
    rw [div_eq_mul_inv]
    exact ((hasSum_geometric_of_norm_lt_one h).mul_left _).mul_right _

def parity (b : Bool) : ℂ := if b then -1 else 1

lemma parity_norm (b : Bool) : ‖parity b‖ = 1 := by cases b <;> simp [parity]

lemma model_series (hK : Strong K) (hN : 1 ≤ N) (b : Bool) :
    HasSum (fun j : ℕ => parity b ^ j * (rowTerm K (j+1) N : ℂ))
      (model K N b : ℂ) := by
  have he : (model K N b : ℂ) =
      ∑ j ∈ range N, parity b ^ j * (rowTerm K (j+1) N : ℂ) := by
    have hI : Icc 1 N = Ico 1 (N+1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    rw [model, ofReal_sum, hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_comm 1 j]
    cases b <;> simp [parity, pow_succ]
  rw [he]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro j hj
  have hj' : N < j+1 := Nat.lt_succ_of_le (le_of_not_gt (mt mem_range.mpr hj))
  rw [row_zero hK hN hj', ofReal_zero, mul_zero]

lemma model_formula (hK : Strong K) (hS : sizeW K = scaled (blockL K))
    (hp : Spectrum (blockL K) a c z) (hN : 1 ≤ N) (b : Bool) :
    (model K N b : ℂ) = integralJ (blockL K) a (Real.log N) (parity b) :=
  (model_series hK hN b).unique
    ((integral_series (block_pos hK) hp (parity_norm b) (Real.log N)).congr_fun
      fun j => row_formula hK hS (right_pos hp) (parity_norm b) j N)

end Ig04Core.Mell
