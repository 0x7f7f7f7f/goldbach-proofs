import Conjectures.TriangleLogSaving.Rv01.DiskBudget

noncomputable section
namespace TriangleRv01.Circle.Plan
open Osc Low Complex MeasureTheory Finset
open scoped Classical
variable {c : Case} (a : Plan c)

def atLine (r : ℕ) (t : ℝ) := if r=1 then 0 else t

def piece (U : ℕ → ℕ → ℂ) (z : ℂ) (r k : ℕ) (t : ℝ) :=
  z^k * (sample (U r k) t:ℂ)

def drift (U : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ) (t : ℝ) :=
  ∑ k ∈ a.tail, piece U z r k t

def joined (U : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ) (t : ℝ) :=
  ∑ k ∈ a.e.layers, piece U z r k (atLine r t)

def separate (_a : Plan c) (U : ℕ → ℕ → ℂ) (z : ℂ) (rk : ℕ × ℕ) (t : ℝ) :=
  piece U z rk.1 rk.2 (atLine (rk.1*c.p^rk.2) t)

lemma piece_ct (U : ℕ → ℕ → ℂ) (z : ℂ) (r k : ℕ) : Continuous (piece U z r k) :=
  continuous_const.mul (continuous_ofReal.comp (sample_ct _))

lemma piece_flip (U : ℕ → ℕ → ℂ) (z : ℂ) (r k : ℕ) : Anti (piece U z r k) := by
  intro t
  simp only [piece,sample_flip _ t,ofReal_neg,mul_neg]

lemma piece_bound (U : ℕ → ℕ → ℂ) (z : ℂ) (r k : ℕ) (t : ℝ) :
    ‖piece U z r k t‖ ≤ ‖z‖^k * ‖U r k‖ := by
  rw [piece,norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sample_bound _ _) (by positivity)

lemma drift_ct (U : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ) : Continuous (a.drift U z r) :=
  continuous_finsetSum _ fun k _ => piece_ct U z r k

lemma drift_flip (U : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ) : Anti (a.drift U z r) := by
  intro t
  simp only [drift,piece_flip _ _ _ _ t,sum_neg_distrib]

lemma drift_bound (U : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ) (t : ℝ) :
    ‖a.drift U z r t‖ ≤ a.d U z r :=
  (norm_sum_le _ _).trans <| sum_le_sum fun k _ => piece_bound _ _ _ _ _

lemma joined_split (U : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ) (t : ℝ) :
    a.joined U z r t = (sample (U r 0) (atLine r t):ℂ) + a.drift U z r (atLine r t) := by
  unfold joined
  rw [← add_sum_erase _ _ a.e.layer_zero]
  simp only [drift,tail,piece,pow_zero,one_mul]

variable {U : ℕ → ℕ → ℂ} {r k : ℕ}

lemma average_at (h : a.Estimates U) (r : ℕ) {v : ℝ → ℂ} {b : ℝ}
    (hc : Continuous v) (ha : Anti v) (hb : ∀ t, ‖v t‖ ≤ b) :
    ‖∫ t, exp (((sample (U r 0) (atLine r t):ℂ)+v (atLine r t))*I) ∂unitLaw‖ ≤
      Real.exp (a.toll U r + 6*b^2) := by
  by_cases he : r = 1
  · have hn : r ∉ a.high := fun hr => a.high_ne hr he
    simp only [atLine,he,ite_true,integral_const,probReal_univ,one_smul,toll,
      if_neg (show 1 ∉ a.high by rwa [he] at hn),zero_div,sub_zero]
    exact (fixed_bound _ (hb 0)).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg b]))
  simp only [atLine,if_neg he,toll]
  by_cases hr : r ∈ a.high
  · rw [if_pos hr]
    exact (axis_fine (h.central _ hr) hc ha hb).trans (Real.exp_le_exp.mpr (by linarith))
  rw [if_neg hr]
  exact (axis_crude _ hc ha hb).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg b]))

lemma avg_joined (h : a.Estimates U) (z : ℂ) (r : ℕ) :
    ‖∫ t, exp (a.joined U z r t*I) ∂unitLaw‖ ≤
      Real.exp (a.toll U r + 7*(a.d U z r)^2) := by
  simp only [a.joined_split]
  exact (a.average_at h r (a.drift_ct _ _ _) (a.drift_flip _ _ _) (a.drift_bound _ _ _)).trans
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (a.d U z r)]))

lemma avg_zero (h : a.Estimates U) (z : ℂ) (r : ℕ) :
    ‖∫ t, exp (a.separate U z (r,0) t*I) ∂unitLaw‖ ≤ Real.exp (a.toll U r) := by
  have hv := a.average_at h r (v:=fun _ => 0) (b:=0) continuous_const
    (by intro t; simp) (by simp)
  simpa only [separate,piece,add_zero,pow_zero,one_mul,mul_one,zero_pow (by decide : 2≠0),
    mul_zero] using hv

lemma avg_piece (U : ℕ → ℕ → ℂ) (z : ℂ) (hr : r ∈ a.rows) (hk : k ∈ a.tail) :
    ‖∫ t, exp (a.separate U z (r,k) t*I) ∂unitLaw‖ ≤ Real.exp ((‖z‖^k*‖U r k‖)^2) := by
  have he : r*c.p^k ≠ 1 := by
    have h₁ := (a.row_mem hr).1
    have h₂ := one_lt_pow₀ a.e.legal.prime.one_lt (mem_erase.mp hk).1
    exact (lt_of_lt_of_le h₂ (Nat.le_mul_of_pos_left _ h₁)).ne'
  have h := axis_crude 0 (piece_ct U z r k) (piece_flip U z r k) (piece_bound U z r k)
  simp only [sample,zero_mul,zero_re,ofReal_zero,zero_add] at h
  simp only [separate,atLine,if_neg he]
  exact h.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖z‖^k * ‖U r k‖)]))

lemma avg_separate (h : a.Estimates U) (z : ℂ) (hr : r ∈ a.rows) :
    ‖∏ k ∈ a.e.layers, ∫ t, exp (a.separate U z (r,k) t*I) ∂unitLaw‖ ≤
      Real.exp (a.toll U r + 7*(a.d U z r)^2) := by
  rw [norm_prod,← mul_prod_erase _ _ a.e.layer_zero,Real.exp_add]
  refine mul_le_mul (a.avg_zero h z r) ?_ (prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun k hk => a.avg_piece U z hr hk)).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hh : ∑ k ∈ a.tail, (‖z‖^k*‖U r k‖)^2 ≤ (a.d U z r)^2 :=
    sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)
  exact hh.trans (by nlinarith [sq_nonneg (a.d U z r)])

end TriangleRv01.Circle.Plan
end
