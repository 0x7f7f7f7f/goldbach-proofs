import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped ArithmeticFunction.Moebius
namespace GridStability.Mobius

/- The zero term vanishes, so all summations may run over the naturals. -/
def damp (a : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ (-a)

def cost (a : ℝ) : ℝ := ∑' d, damp a d

def coeff (d : ℕ) : ℝ := (μ d : ℝ) * damp (1/2) d

def piece (f : ℝ → ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  coeff d * f (r + Real.log d)

def W (f : ℝ → ℝ) (r : ℝ) : ℝ := ∑' d, piece f d r

theorem damp_nonneg (a : ℝ) (d : ℕ) : 0 ≤ damp a d :=
  Real.rpow_nonneg (by positivity) _

theorem damp_zero {a : ℝ} (ha : 0 < a) : damp a 0 = 0 := by
  unfold damp
  rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr ha.ne')]

theorem damp_pos_eq (a : ℝ) {d : ℕ} (hd : d ≠ 0) :
    damp a d = Real.exp (-(a * Real.log d)) := by
  rw [damp, Real.rpow_def_of_pos (by positivity : (0:ℝ) < d)]
  congr 1
  ring

theorem damp_mul (a : ℝ) (d e : ℕ) :
    damp a (d*e) = damp a d * damp a e := by
  unfold damp
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

theorem damp_shift {a : ℝ} (ha : 0 < a) (r : ℝ) (d : ℕ) :
    damp (1/2) d * Real.exp (-(a * (r + Real.log d))) =
      damp (a + 1/2) d * Real.exp (-(a*r)) := by
  by_cases hd : d = 0
  · subst d
    rw [damp_zero (by norm_num : (0:ℝ) < 1/2), damp_zero (by positivity : 0 < a+1/2),
      zero_mul, zero_mul]
  rw [damp_pos_eq _ hd, damp_pos_eq _ hd, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem summable_damp {a : ℝ} (ha : 1 < a) : Summable (damp a) :=
  Real.summable_nat_rpow.mpr (by linarith)

theorem cost_nonneg (a : ℝ) : 0 ≤ cost a :=
  tsum_nonneg (damp_nonneg a)

theorem coeff_bound (d : ℕ) : |coeff d| ≤ damp (1/2) d := by
  rw [coeff, abs_mul, abs_of_nonneg (damp_nonneg _ _)]
  exact mul_le_of_le_one_left (damp_nonneg _ _) (by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d)))

theorem piece_bound {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C * Real.exp (-|x|)) (r : ℝ) (d : ℕ) :
    ‖piece f d r‖ ≤ damp (3/2) d * (C * Real.exp (-r)) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf 0)
  rw [piece, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ damp (1/2) d * (C * Real.exp (-(r + Real.log d))) := by
      refine mul_le_mul (coeff_bound d) ((hf _).trans ?_) (abs_nonneg _) (damp_nonneg _ _)
      exact mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg (le_abs_self _))) hC
    _ = _ := by
      have he := damp_shift (a := 1) zero_lt_one r d
      rw [one_mul, one_mul, show (1:ℝ) + 1/2 = 3/2 by norm_num] at he
      rw [mul_left_comm _ C, he, mul_left_comm C]

theorem value_bound {f : ℝ → ℝ} (hb : bounded f) (r : ℝ) :
    |f r| ≤ Real.exp (-|r|) := by
  simpa using hb 0 (by decide) r

theorem abs_sum_bound {g : ℕ → ℝ} {a K : ℝ} (ha : 1 < a)
    (hg : ∀ d, ‖g d‖ ≤ damp a d * K) : |∑' d, g d| ≤ cost a * K := by
  have h := (summable_damp ha).mul_right K
  have hn := (Summable.of_norm_bounded h hg).norm
  rw [← Real.norm_eq_abs, cost, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hg h)

end GridStability.Mobius

