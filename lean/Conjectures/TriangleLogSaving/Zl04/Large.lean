import Conjectures.TriangleLogSaving.Za01

/- Uses the Gaussian moments, differentiation and symmetry from
   Za01.Theta by xiao-qiu-qiu. -/

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone
open ZetaWindow.Theta

private lemma term_smooth (j d n : ℕ) : ContDiff ℝ j (term d n) := by
  unfold term arg
  fun_prop

private lemma term_rec (j d n : ℕ) (x : ℝ) :
    iteratedDeriv (j+1) (term d n) x =
      rate d * iteratedDeriv j (term d n) x - 2 * iteratedDeriv j (term (d+1) n) x := by
  have h₁ : ContDiff ℝ j (fun y => rate d * term d n y) :=
    contDiff_const.mul (term_smooth j d n)
  have h₂ : ContDiff ℝ j (fun y => 2 * term (d+1) n y) :=
    contDiff_const.mul (term_smooth j (d+1) n)
  rw [iteratedDeriv_succ', show deriv (term d n) =
      fun y => rate d * term d n y - 2 * term (d+1) n y from
        funext fun y => (term_deriv d n y).deriv,
      iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private lemma sum_rec (j d : ℕ) (x : ℝ) :
    HasSum (fun n => iteratedDeriv j (term d n) x) (iteratedDeriv j (moment d) x) := by
  induction j generalizing d with
  | zero => simpa [moment] using (summable_term d x).hasSum
  | succ j ih =>
    simp_rw [term_rec j d]
    rw [iteratedDeriv_succ', deriv_moment, iterated_moment_sub]
    exact ((ih d).mul_left _).sub ((ih (d+1)).mul_left _)

private lemma sum_phi (j : ℕ) (x : ℝ) :
    HasSum (fun n => iteratedDeriv (j+2) (term 0 n) x -
      (1/4) * iteratedDeriv j (term 0 n) x) (iteratedDeriv j phi x) := by
  have h := ((sum_rec (j+2) 0 x).sub ((sum_rec j 0 x).mul_left (1/4)))
  rw [phi_eq, iterated_moment_sub]
  have hm (i d : ℕ) : iteratedDeriv (i+1) (moment d) x =
      rate d * iteratedDeriv i (moment d) x - 2 * iteratedDeriv i (moment (d+1)) x := by
    rw [iteratedDeriv_succ', deriv_moment, iterated_moment_sub]
  convert h using 1
  rw [hm (j+1) 0, hm j 0, hm j 1]
  norm_num [rate]
  ring

private lemma arg_der (j n : ℕ) (x : ℝ) :
    iteratedDeriv j (arg n) x = 2^j * arg n x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : deriv (arg n) = fun y => 2 * arg n y := by
      funext y
      apply HasDerivAt.deriv
      unfold arg
      convert ((hasDerivAt_id' y).const_mul 2).exp.const_mul (π * ((n : ℝ) + 1) ^ 2)
        using 1
      ring
    rw [iteratedDeriv_succ', he, iteratedDeriv_const_mul_field, ih, pow_succ]
    ring

private lemma split_term (j n : ℕ) (x : ℝ) :
    iteratedDeriv j (term 1 n) x =
      (∑ i ∈ Finset.range j, (j.choose i : ℝ) * iteratedDeriv i (term 0 n) x *
        (2^(j-i) * arg n x)) + iteratedDeriv j (term 0 n) x * arg n x := by
  have he : term 1 n = term 0 n * arg n := by
    funext y
    simp [term, mul_comm]
  have ha : ContDiff ℝ j (arg n) := by unfold arg; fun_prop
  rw [he, iteratedDeriv_mul (term_smooth j 0 n).contDiffAt ha.contDiffAt,
    Finset.sum_range_succ]
  simp only [arg_der, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]

private lemma small_binom (j : ℕ) (u : ℝ) (hu : 0 < u) (hj : 20 * (j : ℝ) ≤ u) :
    (∑ i ∈ Finset.range j, (2/u)^(j-i) * (j.choose i : ℝ)) ≤ 1/4 := by
  have h : (1 + 2/u)^j ≤ (5/4 : ℝ) := by
    calc
      _ ≤ Real.exp (2/u)^j := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = Real.exp ((j : ℝ) * (2/u)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1/10) := by
        apply Real.exp_monotone
        rw [← mul_div_assoc, div_le_iff₀ hu]
        linarith
      _ ≤ 1 / (1 - 1/10) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  rw [add_pow, Finset.sum_range_succ] at h
  simp only [one_pow, one_mul, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero] at h
  linarith

private lemma rem_bound (j : ℕ) (u A : ℝ) (hu : 0 < u) (hj : 20 * (j : ℝ) ≤ u)
    (hA : 0 ≤ A) (D : ℕ → ℝ) (hd : ∀ i ≤ j, u^(j-i) * |D i| ≤ A) :
    |∑ i ∈ Finset.range j, (j.choose i : ℝ) * D i * (2^(j-i) * u)| ≤ 1/4 * (u*A) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (small_binom j u hu hj)
    (mul_nonneg hu.le hA))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (show 0 ≤ 2^(j-i)*u by positivity)]
  calc
    _ = (2/u)^(j-i) * (j.choose i : ℝ) * (u * (u^(j-i) * |D i|)) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hd i (Finset.mem_range.mp hi).le) hu.le) (by positivity)

private lemma step_bound (j n : ℕ) (x : ℝ) (hu : 1 ≤ arg n x)
    (hj : 20 * (j : ℝ) ≤ arg n x)
    (hd : ∀ i ≤ j, arg n x^(j-i) * |iteratedDeriv i (term 0 n) x| ≤
      (-1)^j * iteratedDeriv j (term 0 n) x) :
    arg n x * ((-1)^j * iteratedDeriv j (term 0 n) x) ≤
      (-1)^(j+1) * iteratedDeriv (j+1) (term 0 n) x := by
  let D := fun i => iteratedDeriv i (term 0 n) x
  let u := arg n x
  let A := (-1 : ℝ)^j * D j
  let R := ∑ i ∈ Finset.range j, (j.choose i : ℝ) * D i * (2^(j-i) * u)
  have hA : 0 ≤ A := le_trans (by simp) (hd j le_rfl)
  have hR : |R| ≤ 1/4 * (u*A) := rem_bound j u A (by linarith) hj hA D hd
  have he : - (1/4 * (u*A)) ≤ (-1)^j * R := by
    apply (abs_le.mp ?_).1
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hR
  rw [term_rec, split_term, pow_succ]
  change u * A ≤ (-1)^j * (-1) * (rate 0 * D j - 2 * (R + D j * u))
  rw [show rate 0 = 1/2 by norm_num [rate]]
  have hA' : A ≤ u*A := le_mul_of_one_le_left hA hu
  unfold A at *
  linarith only [he, hA']

private lemma all_bound (j n : ℕ) (x : ℝ) (hu : 1 ≤ arg n x)
    (hj : 20 * (j : ℝ) ≤ arg n x) :
    ∀ i ≤ j, arg n x^(j-i) * |iteratedDeriv i (term 0 n) x| ≤
      (-1)^j * iteratedDeriv j (term 0 n) x := by
  induction j with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [abs_of_nonneg (term_nonneg 0 n x)]
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    have hl : 20 * (j : ℝ) ≤ arg n x := by linarith
    specialize ih hl
    have hs := step_bound j n x hu hl ih
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · have ha := ih j le_rfl
      simp only [Nat.sub_self, pow_zero, one_mul] at ha
      have hpos := (mul_nonneg (show 0 ≤ arg n x by linarith)
        ((abs_nonneg _).trans ha)).trans hs
      have he := abs_of_nonneg hpos
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at he
      rw [Nat.sub_self, pow_zero, one_mul, he]
    · have hi' : i ≤ j := by omega
      rw [show j + 1 - i = j-i+1 by omega, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih i hi') (by linarith)).trans hs

private lemma lower_term (k n : ℕ) (x : ℝ) (hu : 40 * (k + 1 : ℝ) ≤ arg n x) :
    Real.exp (x/2 - arg n x) * (arg n x)^(2*k+2) / 2 ≤
      iteratedDeriv (2*k+2) (term 0 n) x - (1/4) * iteratedDeriv (2*k) (term 0 n) x := by
  have h₁ : 1 ≤ arg n x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := all_bound (2*k+2) n x h₁ (by push_cast; linarith)
  rw [Even.neg_one_pow (show Even (2*k+2) from ⟨k+1, by omega⟩), one_mul] at h
  have hb := h 0 (by omega)
  simp only [Nat.sub_zero, iteratedDeriv_zero, term, pow_zero, one_mul,
    abs_of_pos (Real.exp_pos _)] at hb
  have hc := h (2*k) (by omega)
  rw [show 2*k+2-2*k = 2 by omega] at hc
  have hd := (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _)
    (one_le_pow₀ h₁)).trans hc)
  linarith [abs_nonneg (iteratedDeriv (2*k) (term 0 n) x),
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h₁)).trans hc]

theorem large (k : ℕ) (x : ℝ) (hx : 40 * (k + 1 : ℝ) ≤ π * Real.exp (2 * |x|)) :
    Real.exp (|x|/2 - π * Real.exp (2 * |x|)) * (π * Real.exp (2 * |x|))^(2*k+2) / 2 ≤
      iteratedDeriv (2*k) phi x := by
  have he : iteratedDeriv (2*k) phi x = iteratedDeriv (2*k) phi |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    have hs := iteratedDeriv_comp_neg (2*k) phi x
    rw [show (fun y => phi (-y)) = phi from funext phi_sym,
      Even.neg_one_pow (show Even (2*k) from ⟨k, by omega⟩), one_smul] at hs
    exact hs
  have hu (n : ℕ) : 40 * (k + 1 : ℝ) ≤ arg n |x| := by
    refine hx.trans ?_
    unfold arg
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ (by simp))) (by positivity)
  rw [he]
  have hl := le_hasSum (sum_phi (2*k) |x|) 0 (fun n _ =>
    le_trans (by unfold arg; positivity) (lower_term k n |x| (hu n)))
  refine le_trans ?_ hl
  simpa [arg] using lower_term k 0 |x| (hu 0)

end PhiCone
