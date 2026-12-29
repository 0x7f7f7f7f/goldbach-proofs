import Mathlib

/-! Second order expansions along the parabolic scaling. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace AQ.Walk

def scale (n : ℕ) : ℝ := (Real.sqrt n)⁻¹
def s (n : ℕ) : ℂ := scale n

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem s_zero : Tendsto s atTop (𝓝 0) := by
  unfold s
  simpa only [s, Complex.ofReal_zero, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp scale_zero

theorem scale_sq {n : ℕ} (hn : 0 < n) : (n : ℝ) * scale n ^ 2 = 1 := by
  rw [scale, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀]
  exact_mod_cast hn.ne'

theorem s_sq {n : ℕ} (hn : 0 < n) : (n : ℂ) * s n ^ 2 = 1 := by
  unfold s
  exact_mod_cast scale_sq hn

theorem s_cube : Tendsto (fun n : ℕ => (n : ℂ) * s n ^ 3) atTop (𝓝 0) := by
  apply s_zero.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [pow_succ, ← mul_assoc, s_sq hn, one_mul]

def pol (a b c : ℂ) (n : ℕ) : ℂ := a + s n * b + s n ^ 2 * c

structure Jet (f : ℕ → ℂ) (a b c : ℂ) : Prop where
  lim : Tendsto f atTop (𝓝 a)
  err : Tendsto (fun n : ℕ => (n : ℂ) * (f n - pol a b c n)) atTop (𝓝 0)

theorem jet_pol (a b c : ℂ) : Jet (pol a b c) a b c := by
  constructor
  · unfold pol
    simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using
      ((tendsto_const_nhds (x := a)).add (s_zero.mul_const b)).add
        ((s_zero.pow 2).mul_const c)
  · simp

variable {f g : ℕ → ℂ} {a b c d e u : ℂ}

theorem jet_const (a : ℂ) : Jet (fun _ => a) a 0 0 := by
  simpa only [pol, mul_zero, add_zero]
    using (show Jet (fun n => pol a 0 0 n) a 0 0 from jet_pol a 0 0)

theorem Jet.add (hf : Jet f a b c) (hg : Jet g d e u) :
    Jet (fun n => f n + g n) (a+d) (b+e) (c+u) := by
  refine ⟨hf.lim.add hg.lim, ?_⟩
  have h := hf.err.add hg.err
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold pol
  ring

theorem Jet.mul (hf : Jet f a b c) (hg : Jet g d e u) :
    Jet (fun n => f n * g n) (a*d) (a*e+b*d) (a*u+b*e+c*d) := by
  refine ⟨hf.lim.mul hg.lim, ?_⟩
  have h := ((hf.err.mul hg.lim).add ((jet_pol a b c).lim.mul hg.err)).add
    (s_cube.mul ((tendsto_const_nhds (x := b*u+c*e)).add (s_zero.mul_const (c*u))))
  simp only [zero_mul, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold pol
  ring

theorem Jet.coeff (hf : Jet f a b c) (r : ℂ) :
    Jet (fun n => r * f n) (r*a) (r*b) (r*c) := by
  simpa only [zero_mul, add_zero] using (jet_const r).mul hf

theorem jet_sum {J : Type} (S : Finset J) {F : J → ℕ → ℂ} {A B C : J → ℂ}
    (h : ∀ i ∈ S, Jet (F i) (A i) (B i) (C i)) :
    Jet (fun n => ∑ i ∈ S, F i n) (∑ i ∈ S, A i) (∑ i ∈ S, B i) (∑ i ∈ S, C i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using jet_const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem jet_exp (a : ℂ) :
    Jet (fun n => Complex.exp (s n * a)) 1 a (a ^ 2 / 2) := by
  have hx := s_zero.mul_const a
  rw [zero_mul] at hx
  constructor
  · simpa only [Complex.exp_zero, Function.comp_def] using
      (Complex.continuous_exp.tendsto _).comp hx
  have h := (s_cube.norm.mul_const (‖a‖ ^ 3)).mul
    ((Real.continuous_exp.tendsto _).comp hx.norm)
  simp only [norm_zero, zero_mul, Function.comp_def] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards with n
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (s n * a) 3
  rw [show (∑ i ∈ Finset.range 3, (s n * a) ^ i / (i.factorial : ℂ)) =
        pol 1 a (a ^ 2 / 2) n by
      norm_num [Finset.sum_range_succ, Nat.factorial, pol]
      ring] at he
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg (n : ℂ))).trans_eq ?_
  simp only [norm_mul, norm_pow, mul_pow]
  ring

theorem jet_exp_sq (a : ℂ) :
    Jet (fun n => Complex.exp (s n ^ 2 * a)) 1 0 a := by
  have hx := (s_zero.pow 2).mul_const a
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hx
  constructor
  · simpa only [Complex.exp_zero, Function.comp_def] using
      (Complex.continuous_exp.tendsto _).comp hx
  have h := ((s_cube.norm.mul s_zero.norm).mul_const (‖a‖ ^ 2)).mul
    ((Real.continuous_exp.tendsto _).comp hx.norm)
  simp only [norm_zero, zero_mul, Function.comp_def] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards with n
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (s n ^ 2 * a) 2
  rw [show (∑ i ∈ Finset.range 2, (s n ^ 2 * a) ^ i / (i.factorial : ℂ)) =
        pol 1 0 a n by simp [Finset.sum_range_succ, pol]] at he
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg (n : ℂ))).trans_eq ?_
  simp only [norm_mul, norm_pow, mul_pow]
  ring

theorem Jet.sub_err (hf : Jet f a b c) (hg : Jet g a b c) :
    Tendsto (fun n : ℕ => (n : ℂ) * (f n - g n)) atTop (𝓝 0) := by
  have h := hf.err.sub hg.err
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => by ring)

end AQ.Walk
