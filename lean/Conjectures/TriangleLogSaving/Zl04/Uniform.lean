import Conjectures.TriangleLogSaving.Za01

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone

/- The moments and their differential recurrence are from the verified ZA01 proof. -/
open ZetaWindow.Theta Real

private lemma arg_lower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x / 2 - arg n x / 2 ≤ -x - n := by
  have ho : 1 ≤ ((n : ℝ) + 1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : 3 * (2*x + (n : ℝ) + 1) ≤ arg n x := by
    unfold arg
    calc
      _ ≤ 3 * ((n : ℝ) + 1)^2 * (2*x+1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ho) hx, Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := by gcongr <;> first | exact pi_gt_three.le | exact add_one_le_exp _
  linarith

private lemma term_est (n d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    term d n x ≤ exp (-(n:ℝ)) * (2^d * d.factorial * exp (-x)) := by
  have hp : 0 ≤ arg n x / 2 := by unfold arg; positivity
  have h := (div_le_iff₀ (show 0 < (d.factorial:ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp _ hp d)
  calc
    _ = (arg n x / 2)^d * 2^d * exp (x / 2 - arg n x) := by
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), term]
    _ ≤ exp (arg n x / 2) * d.factorial * 2^d * exp (x / 2 - arg n x) := by gcongr
    _ = exp (x / 2 - arg n x / 2) * (2^d * d.factorial) := by
      rw [show x / 2 - arg n x / 2 = arg n x / 2 + (x / 2 - arg n x) by ring, exp_add]
      ring
    _ ≤ exp (-(n:ℝ) + -x) * (2^d * d.factorial) := by
      gcongr
      linarith [arg_lower n hx]
    _ = _ := by rw [exp_add]; ring

private def cGeo := ∑' n : ℕ, exp (-(n:ℝ))
private lemma cGeo_pos : 0 < cGeo := by
  have h : Summable (fun n : ℕ => exp (-(n:ℝ))) := by
    simpa using summable_exp_neg_nat
  exact h.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

private lemma mb (d k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |iteratedDeriv k (moment d) x| ≤
      cGeo * 8^k * 2^d * (d+k).factorial * exp (-x) := by
  have hc := cGeo_pos
  induction k generalizing d with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, mul_one, Nat.add_zero, moment, abs_of_nonneg
      (tsum_nonneg fun n => term_nonneg d n x)]
    have h : Summable (fun n : ℕ => exp (-(n:ℝ))) := by
      simpa using summable_exp_neg_nat
    refine ((summable_term d x).tsum_le_tsum (fun n => term_est n d hx)
      (h.mul_right (2^d * d.factorial * exp (-x)))).trans_eq ?_
    rw [h.tsum_mul_right, cGeo]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_moment, iterated_moment_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ rate d by unfold rate; positivity),
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih d)
      (show 0 ≤ rate d by unfold rate; positivity))
      (mul_le_mul_of_nonneg_left (ih (d+1)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    rw [show d+1+k = d+k+1 by omega, show d+(k+1) = d+k+1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_add,
      pow_succ, pow_succ, rate]
    have hp : 0 ≤ cGeo * 8^k * 2^d * ((d+k).factorial:ℝ) * exp (-x) := by positivity
    nlinarith only [hp, mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hp,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp]


private lemma fact_aux (n : ℕ) :
    ((n+2).factorial : ℝ) ≤ 2 * 3^n * n.factorial := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [show n.succ + 2 = (n+2).succ by omega, Nat.factorial_succ (n+2),
      Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul, pow_succ]
    push_cast
    calc
      _ ≤ ((n:ℝ) + 2 + 1) * (2 * 3^n * n.factorial) := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ (n:ℝ) * 3^n * n.factorial by positivity]

private lemma bright (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |iteratedDeriv n phi x| ≤ 56 * cGeo * 24^n * n.factorial * exp (-x) := by
  have hc := cGeo_pos
  rw [Theta.phi_eq, iterated_moment_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<4 by norm_num),
    abs_of_pos (show (0:ℝ)<6 by norm_num)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mb 2 n hx)
      (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (mb 1 n hx) (by norm_num : (0:ℝ) ≤ 6))).trans ?_
  rw [Nat.add_comm 2 n, Nat.add_comm 1 n, show (24:ℝ) = 8 * 3 by norm_num, mul_pow]
  have ha : ((n+1).factorial:ℝ) ≤ (n+2).factorial := by exact_mod_cast Nat.factorial_le (by omega : n+1 ≤ n+2)
  have hb := fact_aux n
  have gp : 0 ≤ cGeo * 8^n * exp (-x) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right ha gp, mul_le_mul_of_nonneg_right hb gp]

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ,
      |iteratedDeriv n phi x| ≤ C * 24^n * n.factorial * exp (-|x|) := by
  refine ⟨56*cGeo, mul_pos (by norm_num) cGeo_pos, fun n x => ?_⟩
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact bright n hx
  have he := iteratedDeriv_comp_neg n phi x
  rw [show (fun y => phi (-y)) = phi from funext phi_sym, smul_eq_mul] at he
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonpos hx]
  exact bright n (neg_nonneg.mpr hx)

end PhiCone
