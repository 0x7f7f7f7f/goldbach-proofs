import Conjectures.TriangleLogSaving.Zd04.Regular.Integrals

noncomputable section
open Real ZetaWindow
namespace HalfLog
namespace Regular

variable {g : ℂ → ℂ}

private lemma moment_step (hg : flat g) (j l : ℕ) (x : ℝ) :
    iteratedDeriv (j+1) (moment g l) x = rate l * iteratedDeriv j (moment g l) x +
      2 * iteratedDeriv j (moment g (l+1)) x := by
  have ha : ContDiff ℝ j (fun y => rate l * moment g l y) :=
    contDiff_const.mul (moment_smooth hg j l)
  have hb : ContDiff ℝ j (fun y => 2 * moment g (l+1) y) :=
    contDiff_const.mul (moment_smooth hg j (l+1))
  rw [iteratedDeriv_succ', deriv_moment hg,
    iteratedDeriv_fun_add ha.contDiffAt hb.contDiffAt, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]

lemma moment_iterated_bound (hg : flat g) (n : ℕ) (hn : 1 ≤ n) (j l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      |iteratedDeriv j (moment g l) x| ≤ C * exp ((1/2 - 2*(n:ℝ))*x) := by
  induction j generalizing l with
  | zero => simpa only [iteratedDeriv_zero] using moment_bound hg n l hn
  | succ j ih =>
    obtain ⟨A, hA, ha⟩ := ih l
    obtain ⟨B, hB, hb⟩ := ih (l+1)
    refine ⟨|rate l| * A + |(2:ℝ)| * B, by positivity, fun x => ?_⟩
    rw [moment_step hg, add_mul, mul_assoc, mul_assoc (|(2:ℝ)|)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))

/- Reflection transfers the bounds to the other half-line for every derivative. -/
lemma packet_bound (hg : flat g) (hs : sym (packet g)) (j : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |iteratedDeriv j (packet g) x| ≤ C * exp (-a*|x|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|a| + 1)
  have hn1 : 1 ≤ n := by
    have hn' : (1:ℝ) ≤ n := by linarith [abs_nonneg a]
    exact_mod_cast hn'
  obtain ⟨C, hC, h⟩ := moment_iterated_bound hg n hn1 j 0
  rw [← packet_eq] at h
  refine ⟨C, hC, fun x => ?_⟩
  have he : |iteratedDeriv j (packet g) x| = |iteratedDeriv j (packet g) (abs x)| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx]
    have hr := iteratedDeriv_comp_neg j (packet g) x
    rw [show (fun y => packet g (-y)) = packet g from funext hs, smul_eq_mul] at hr
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using congrArg abs hr
  rw [he]
  refine (h |x|).trans (mul_le_mul_of_nonneg_left (exp_monotone ?_) hC.le)
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self a, abs_nonneg a]) (abs_nonneg x)

end Regular

open Regular in
theorem packet_regular {g : ℂ → ℂ} (hg : flat g) (hs : sym (packet g)) :
    reg (packet g) ∧ rapid (packet g) := by
  refine ⟨⟨fun l => ?_, fun j => ?_⟩, fun a => ?_⟩
  · rw [packet_eq]
    exact moment_smooth hg l 0
  · simpa only [neg_one_mul] using packet_bound hg hs j 1
  · simpa only [iteratedDeriv_zero] using packet_bound hg hs 0 a

end HalfLog
