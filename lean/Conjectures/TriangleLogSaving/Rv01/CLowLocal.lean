import Conjectures.TriangleLogSaving.Rv01.CLowBinary

noncomputable section
namespace TriangleRv01.Low
open Finset MeasureTheory
open scoped ComplexConjugate Classical

def budget : ℕ → ℝ
  | 0 => 0
  | m+1 => 1+14*(m:ℝ)+36*budget m

theorem budget_nn (m : ℕ) : 0 ≤ budget m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [budget]; positivity

lemma norm_add_one (z : ℂ) : ‖1+z‖^2 = 1+2*z.re+‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

lemma even_bound (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 5) :
    ‖1+z‖^(m*2) ≤ 1+2*(m:ℝ)*z.re+budget m*‖z‖^2 := by
  induction m with
  | zero => simp [budget]
  | succ m ih =>
    have hh : ‖1+z‖^2 ≤ 36 :=
      (pow_le_pow_left₀ (norm_nonneg _) (show ‖1+z‖ ≤ 6 by
        simpa using (norm_add_le (1:ℂ) z).trans (by rw [norm_one]; linarith)) 2).trans (by norm_num)
    have he : z.re * (2*z.re+‖z‖^2) ≤ 7*‖z‖^2 := by
      have hx := Complex.abs_re_le_norm z
      have hy : |2*z.re+‖z‖^2| ≤ 7*‖z‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg ‖z‖)]
        nlinarith [norm_nonneg z]
      exact (le_abs_self _).trans <| by
        rw [abs_mul]
        exact (mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    rw [Nat.succ_mul,pow_add,Nat.cast_succ,budget]
    refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
    rw [add_mul]
    have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (budget_nn m) (sq_nonneg ‖z‖))
    have hu := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)
    rw [norm_add_one] at ht ⊢
    linarith only [ht,hu]

def tone (k : ℕ) (t : ℝ) := Osc.cis (2*Real.pi*(k:ℝ)*t)

lemma tone_ct (k : ℕ) : Continuous (tone k) := Osc.cis_cont.comp (continuous_const.mul continuous_id)
lemma tone_norm (k : ℕ) (t : ℝ) : ‖tone k t‖ = 1 := Osc.cis_norm _
lemma tone_zero (t : ℝ) : tone 0 t = 1 := by simp [tone,Osc.cis_zero]

lemma tone_cancel (k : ℕ) (hk : k ≠ 0) : (∫ t, tone k t ∂Osc.unitLaw) = 0 := by
  have he := ortho_one k 0
  change (∫ t, tone k t * conj (tone 0 t) ∂Osc.unitLaw) = _ at he
  simpa only [tone_zero,map_one,mul_one,if_neg hk] using he

def localSum (T : ℕ) (r t : ℝ) :=
  ∑ j : Fin (T+1), (r:ℂ)^j.val * tone j.val t

def tailSum (T : ℕ) (r t : ℝ) :=
  ∑ j : Fin T, (r:ℂ)^(j.val+1) * tone (j.val+1) t

lemma split_local (T : ℕ) (r t : ℝ) : localSum T r t = 1 + tailSum T r t := by
  rw [localSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,tone_zero,one_mul,tailSum,Fin.val_succ]

lemma tail_ct (T : ℕ) (r : ℝ) : Continuous (tailSum T r) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (tone_ct _))

lemma tail_cancel (T : ℕ) (r : ℝ) : (∫ t, tailSum T r t ∂Osc.unitLaw) = 0 := by
  unfold tailSum
  have hi (j : Fin T) : Integrable (fun t => (r:ℂ)^(j.val+1)*tone (j.val+1) t) Osc.unitLaw :=
    Osc.unit_int (continuous_const.mul (tone_ct (j.val+1)))
  rw [integral_finsetSum _ fun j _ => hi j]
  refine sum_eq_zero (fun i _ => ?_)
  rw [integral_const_mul,tone_cancel _ (by omega),mul_zero]

lemma tail_size (T : ℕ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) (t : ℝ) :
    ‖tailSum T r t‖ ≤ 5*r := by
  have hg (k : ℕ) : ∑ j : Fin k, r^(j.val+1) ≤ 5*r := by
    induction k with
    | zero => simp [hr]
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,zero_add,pow_one,Fin.val_succ,pow_succ _ (_+1),← sum_mul]
      nlinarith [mul_le_mul_of_nonneg_right ih hr]
  refine (norm_sum_le _ _).trans (le_trans ?_ (hg T))
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,tone_norm,mul_one,norm_pow,Complex.norm_of_nonneg hr]

lemma local_mean (m T : ℕ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) :
    (∫ t, ‖localSum T r t‖^(m*2) ∂Osc.unitLaw) ≤ 1 + (25 * budget m)*r^2 := by
  have hi : Integrable (fun t => ‖localSum T r t‖^(m*2)) Osc.unitLaw := by
    simp only [split_local]
    exact Osc.unit_int ((continuous_const.add (tail_ct T r)).norm.pow _)
  have hc : Integrable (tailSum T r) Osc.unitLaw := Osc.unit_int (tail_ct T r)
  have hj := (hc.re.const_mul (2*(m:ℝ)))
  have hh : Integrable (fun t => 1+2*(m:ℝ)*RCLike.re (tailSum T r t)) Osc.unitLaw :=
    (integrable_const (μ:=Osc.unitLaw) (1:ℝ)).add hj
  have hb : Integrable
      (fun t => 1+2*(m:ℝ)*RCLike.re (tailSum T r t)+25*budget m*r^2) Osc.unitLaw :=
    hh.add (integrable_const (25*budget m*r^2))
  refine (integral_mono hi hb ?_).trans ?_
  · intro t
    have hz := tail_size T hr hu t
    dsimp only
    rw [split_local]
    refine (even_bound m (by linarith : ‖tailSum T r t‖ ≤ 5)).trans ?_
    exact add_le_add le_rfl <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
        (budget_nn m)).trans_eq (by ring)
  rw [integral_add hh (integrable_const _), integral_add (integrable_const _) hj]
  simp only [integral_const_mul,integral_re hc,tail_cancel,integral_const,probReal_univ,
    one_smul,map_zero,mul_zero,add_zero,le_refl]
end TriangleRv01.Low
