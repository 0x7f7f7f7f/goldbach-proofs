import Conjectures.TriangleLogSaving.Za01.Theta.Moments

noncomputable section
open Real
namespace ZetaWindow.Theta

def rightBound (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * weight a x

lemma moment_bound (d : ℕ) : rightBound (rate d) (moment d) := by
  have hs := summable_major d 0
  have hp : 0 < ∑' n, major d 0 n :=
    lt_of_lt_of_le (by unfold major; positivity : 0 < major d 0 0)
      (hs.le_tsum 0 (fun n _ => by unfold major; positivity))
  refine ⟨_, hp, fun x hx => ?_⟩
  have hm : 0 ≤ moment d x := tsum_nonneg fun n => term_nonneg d n x
  rw [abs_of_nonneg hm, ← hs.tsum_mul_right]
  exact (summable_term d x).tsum_le_tsum (fun n => term_le d n hx) (hs.mul_right _)

lemma rightBound.mono {a b : ℝ} {f : ℝ → ℝ} (h : rightBound a f) (hab : a ≤ b) :
    rightBound b f := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact exp_monotone (sub_le_sub (mul_le_mul_of_nonneg_right hab hx) le_rfl)

lemma rightBound.sub_mul {a : ℝ} {f g : ℝ → ℝ}
    (hf : rightBound a f) (hg : rightBound a g) (c e : ℝ) :
    rightBound a (fun x => c * f x - e * g x) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨|c| * C + |e| * D + 1, by positivity, fun x hx => ?_⟩
  calc
    _ ≤ |c * f x| + |e * g x| := abs_sub _ _
    _ ≤ |c| * (C * weight a x) + |e| * (D * weight a x) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg c))
        (mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg e))
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

lemma iterated_moment_sub (k d r : ℕ) (c e : ℝ) :
    iteratedDeriv k (fun x => c * moment d x - e * moment r x) =
      fun x => c * iteratedDeriv k (moment d) x - e * iteratedDeriv k (moment r) x := by
  funext x
  have hf : ContDiff ℝ k (fun y => c * moment d y) := contDiff_const.mul (moment_smooth k d)
  have hg : ContDiff ℝ k (fun y => e * moment r y) := contDiff_const.mul (moment_smooth k r)
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

lemma moment_decay (k d : ℕ) : rightBound (rate (d+k)) (iteratedDeriv k (moment d)) := by
  induction k generalizing d with
  | zero => simpa using moment_bound d
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_moment, iterated_moment_sub]
    refine ((ih d).mono ?_).sub_mul ((ih (d+1)).mono ?_) _ _
    · simp only [rate, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [show d + 1 + k = d + (k+1) by omega]

lemma theta_eq : theta = moment 0 := by
  funext x
  simp [theta, moment, term, arg]

def phiTerm (n : ℕ) (x : ℝ) : ℝ :=
  (4 * arg n x ^ 2 - 6 * arg n x) * exp (x / 2 - arg n x)

lemma phiTerm_eq (n : ℕ) (x : ℝ) :
    phiTerm n x = 4 * term 2 n x - 6 * term 1 n x := by
  unfold phiTerm term
  ring

lemma phi_sum (x : ℝ) : HasSum (fun n => phiTerm n x) (4 * moment 2 x - 6 * moment 1 x) := by
  simp_rw [phiTerm_eq]
  exact ((summable_term 2 x).hasSum.mul_left 4).sub ((summable_term 1 x).hasSum.mul_left 6)

lemma phi_eq : phi = fun x => 4 * moment 2 x - 6 * moment 1 x :=
  funext fun x => (phi_sum x).tsum_eq

lemma phi_right (k : ℕ) : rightBound (9 / 2 + 2 * (k : ℝ)) (iteratedDeriv k phi) := by
  rw [phi_eq, iterated_moment_sub]
  refine ((moment_decay k 2).mono ?_).sub_mul ((moment_decay k 1).mono ?_) _ _
  all_goals
    simp only [rate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith

lemma phi_lower_right {x : ℝ} (hx : 0 ≤ x) : weight (9 / 2) x ≤ phi x := by
  have hu (n : ℕ) : 3 * exp (2 * x) ≤ arg n x := by
    unfold arg
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact pi_gt_three.le.trans (le_mul_of_one_le_right pi_pos.le
      (one_le_pow₀ (by simp)))
  have h1 := one_le_exp_iff.mpr (show 0 ≤ 2 * x by linarith)
  have hq (n : ℕ) : arg n x ^ 2 ≤ 4 * arg n x ^ 2 - 6 * arg n x := by
    have hn : 3 ≤ arg n x := by linarith [hu n]
    nlinarith
  calc
    weight (9 / 2) x = exp (2*x)^2 * exp (x/2 - arg 0 x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp only [weight, arg, Nat.cast_zero, zero_add, one_pow, mul_one, Nat.cast_ofNat]
      congr 1
      ring
    _ ≤ phiTerm 0 x := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [hu 0] : exp (2*x) ≤ arg 0 x) 2).trans
        (hq 0)
    _ ≤ phi x := by
      apply (phi_sum x).summable.le_tsum 0
      intro n _
      exact mul_nonneg ((sq_nonneg _).trans (hq n)) (exp_pos _).le

end ZetaWindow.Theta
