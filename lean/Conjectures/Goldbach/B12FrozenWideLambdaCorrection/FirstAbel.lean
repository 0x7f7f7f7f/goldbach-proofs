import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.FirstFourier
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Trim

open Finset MeasureTheory
noncomputable section
namespace FWL

def pref (v : ℕ → ℂ) (x : ℕ) : ℂ := ∑ m ∈ Icc 1 x, v m
def wave (v : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ := ∑ m ∈ Icc 1 n, v m * E (m * t)

theorem wave_cont (v : ℕ → ℂ) (n : ℕ) : Continuous (wave v n) := by
  unfold wave
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (fw_cont.comp (continuous_const.mul continuous_id))

theorem wave_abel (v : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    wave v n t = pref v n * E (n*t) + (1 - E t) * poly (pref v) n t := by
  induction n with
  | zero => simp [wave,pref,poly]
  | succ n ih =>
    have hs : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k; simp only [mem_Icc,mem_insert]; omega
    have hn : n+1 ∉ Icc 1 n := by simp
    have hp : pref v (n+1) = v (n+1) + pref v n := by
      unfold pref; rw [hs,sum_insert hn]
    have hw : wave v (n+1) t = v (n+1) * E ((n+1:ℕ)*t) + wave v n t := by
      unfold wave; rw [hs,sum_insert hn]
    rw [hw,hp,ih, Nat.cast_succ, add_mul, one_mul,fw_add]
    unfold poly
    rw [sum_range_succ]
    ring

theorem wave_bound (v : ℕ → ℂ) (n : ℕ) {t w : ℝ} (hw : |t| ≤ w) :
    ‖wave v n t‖^2 ≤ 2 * ‖pref v n‖^2 + 128 * w^2 * ‖poly (pref v) n t‖^2 := by
  have hw0 : 0 ≤ w := (abs_nonneg t).trans hw
  have he : ‖1 - E t‖ ≤ 8 * w := by
    rw [norm_sub_rev,E,mul_comm _ Complex.I]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
    exact mul_le_mul (by linarith only [Real.pi_lt_four]) hw (abs_nonneg _) (by norm_num)
  have hu : ‖wave v n t‖ ≤ ‖pref v n‖ + 8 * w * ‖poly (pref v) n t‖ := by
    rw [wave_abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,fw_norm,mul_one,norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  exact (norm_add_sq_le (norm_nonneg _) hu).trans (le_of_eq (by ring))

theorem wave_integral (v : ℕ → ℂ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    (∫ t in -w..w, ‖wave v n t‖^2) ≤
      4 * w * ‖pref v n‖^2 + 128 * w^2 * ∑ x ∈ range n, ‖pref v x‖^2 := by
  have hc : Continuous (fun t => 128 * w^2 * ‖poly (pref v) n t‖^2) :=
    continuous_const.mul ((poly_cont _ _).norm.pow 2)
  calc
    _ ≤ ∫ t in -w..w, (2 * ‖pref v n‖^2 + 128 * w^2 * ‖poly (pref v) n t‖^2) := by
      exact intervalIntegral.integral_mono_on (neg_le_self hw)
        (((wave_cont v n).norm.pow 2).intervalIntegrable _ _)
        ((continuous_const.add hc).intervalIntegrable _ _) fun t ht => wave_bound v n (abs_le.mpr ht)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul,intervalIntegral.integral_const_mul]
      exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
        (first_parseval_small _ _ hw hw') (by positivity))

def resid (n q r m : ℕ) : ℂ :=
  (f n (U n) (B n) m:ℂ) * Z q m r - D n (U n) (B n) q

theorem wave_eq (n q r : ℕ) (t : ℝ) :
    S n (f n (U n) (B n)) ((r:ℝ)/q + t) - D n (U n) (B n) q * V n t =
    wave (resid n q r) n t := by
  rw [s_eq,V,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_add,fw_add,resid,Z]
  ring

theorem wave_for_q {q n : ℕ} {w K : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hR : ∀ x ≤ n, ∑ r ∈ units q, ‖pref (resid n q r) x‖^2 ≤ K) :
    ∑ r ∈ units q, (∫ t in -w..w,
      ‖S n (f n (U n) (B n)) ((r:ℝ)/q + t) - D n (U n) (B n) q * V n t‖^2) ≤
    4 * w * K + 128 * w^2 * (n * K) := by
  simp only [wave_eq]
  refine (sum_le_sum (fun r _ => wave_integral (resid n q r) n hw hw')).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left (hR n le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (sum_le_sum (fun x hx => hR x (mem_range.mp hx).le)).trans (by simp)

end FWL
