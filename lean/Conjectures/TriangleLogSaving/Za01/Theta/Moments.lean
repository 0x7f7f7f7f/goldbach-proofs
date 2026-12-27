import Conjectures.TriangleLogSaving.Za01.Basic

/- Powers of the Gaussian argument give a family closed under differentiation. -/
noncomputable section
open Real Set
namespace ZetaWindow.Theta

def rate (d : ℕ) : ℝ := 1 / 2 + 2 * (d : ℝ)

def weight (a x : ℝ) : ℝ := exp (a * x - π * exp (2 * x))

def arg (n : ℕ) (x : ℝ) : ℝ := π * ((n : ℝ) + 1) ^ 2 * exp (2 * x)

def term (d n : ℕ) (x : ℝ) : ℝ := arg n x ^ d * exp (x / 2 - arg n x)

def moment (d : ℕ) (x : ℝ) : ℝ := ∑' n, term d n x

lemma term_nonneg (d n : ℕ) (x : ℝ) : 0 ≤ term d n x := by
  unfold term arg
  positivity

lemma term_eq (d n : ℕ) (x : ℝ) :
    term d n x = π ^ d * ((n : ℝ) + 1) ^ (2 * d) * exp (rate d * x - arg n x) := by
  unfold term
  rw [show arg n x ^ d = π ^ d * ((n : ℝ) + 1) ^ (2 * d) * exp (2 * x) ^ d by
        rw [arg, mul_pow, mul_pow, pow_mul],
    mul_assoc, ← exp_nat_mul, ← exp_add]
  congr 2
  unfold rate
  ring

/- On a right half-line the first exponential can be kept in full, with
   an independent summable majorant for the remaining factors. -/
def major (d : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  π ^ d * (((n : ℝ) + 1) ^ (2 * d) * exp (-(π * exp (2 * b)) * n))

lemma summable_major (d : ℕ) (b : ℝ) : Summable (major d b) := by
  let r := π * exp (2 * b)
  have hr : 0 < r := by unfold r; positivity
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul (2*d) hr)
  refine ((hs.mul_right (exp r)).mul_left (π ^ d)).congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one, mul_assoc, ← Real.exp_add, major]
  rw [show -r * ((n : ℝ) + 1) + r = -r * (n : ℝ) by ring]

lemma term_le (d n : ℕ) {b x : ℝ} (hx : b ≤ x) :
    term d n x ≤ major d b n * weight (rate d) x := by
  rw [term_eq, major, weight, ← mul_assoc, mul_assoc _ (exp _) _, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_monotone
  have hn : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ := mul_le_mul_of_nonneg_left hn (show 0 ≤ π * exp (2 * x) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.exp_monotone (show 2 * b ≤ 2 * x by linarith))
    (show 0 ≤ π * (n : ℝ) by positivity)
  unfold arg
  linarith

lemma summable_term (d : ℕ) (x : ℝ) : Summable fun n => term d n x := by
  exact ((summable_major d x).mul_right (weight (rate d) x)).of_nonneg_of_le
    (fun n => term_nonneg d n x) (fun n => term_le d n le_rfl)

lemma term_deriv (d n : ℕ) (x : ℝ) :
    HasDerivAt (term d n) (rate d * term d n x - 2 * term (d+1) n x) x := by
  have ha : HasDerivAt (arg n) (2 * arg n x) x := by
    unfold arg
    convert ((hasDerivAt_id' x).const_mul 2).exp.const_mul (π * ((n : ℝ) + 1) ^ 2)
      using 1
    ring
  have hd := (((hasDerivAt_id' x).const_mul (rate d)).fun_sub ha).exp.const_mul
    (π ^ d * ((n : ℝ) + 1) ^ (2 * d))
  have hs : term (d+1) n x = term d n x * arg n x := by
    unfold term
    rw [pow_succ]
    ring
  rw [hs, funext (term_eq d n)]
  convert hd using 1
  ring

lemma term_bound (d : ℕ) (x : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ y ∈ Ioo (x - 1) (x + 1), ‖term d n y‖ ≤ u n := by
  refine ⟨_, (summable_major d (x - 1)).mul_right (exp (rate d * (x + 1))), ?_⟩
  intro n y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg d n y)]
  refine (term_le d n hy.1.le).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold major; positivity)
  apply Real.exp_monotone
  exact (sub_le_self _ (by positivity)).trans
    (mul_le_mul_of_nonneg_left hy.2.le (by unfold rate; positivity))

lemma moment_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (moment d) (rate d * moment d x - 2 * moment (d+1) x) x := by
  obtain ⟨u, hu, heu⟩ := term_bound d x
  obtain ⟨v, hv, hev⟩ := term_bound (d+1) x
  have hx : x ∈ Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have h := (hu.mul_left ‖rate d‖).add (hv.mul_left ‖(2 : ℝ)‖)
  unfold moment
  rw [← (summable_term d x).tsum_mul_left, ← (summable_term (d+1) x).tsum_mul_left,
    ← ((summable_term d x).mul_left _).tsum_sub ((summable_term (d+1) x).mul_left _)]
  refine hasDerivAt_tsum_of_isPreconnected (g := term d)
    (g' := fun n y => rate d * term d n y - 2 * term (d+1) n y)
    h isOpen_Ioo isPreconnected_Ioo (fun n y _ => term_deriv d n y)
    ?_ hx (summable_term d x) hx
  intro n y hy
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (heu n y hy) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hev n y hy) (norm_nonneg _))

lemma deriv_moment (d : ℕ) :
    deriv (moment d) = fun x => rate d * moment d x - 2 * moment (d+1) x :=
  funext fun x => (moment_deriv d x).deriv

lemma moment_smooth (k d : ℕ) : ContDiff ℝ k (moment d) := by
  induction k generalizing d with
  | zero =>
    simpa using (show Continuous (moment d) from
      continuous_iff_continuousAt.mpr fun x => (moment_deriv d x).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, deriv_moment]
    refine ⟨fun x => (moment_deriv d x).differentiableAt, by simp, ?_⟩
    exact (contDiff_const.mul (ih d)).sub (contDiff_const.mul (ih (d+1)))

end ZetaWindow.Theta
