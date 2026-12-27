import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedMoments27
import Mathlib.Analysis.SpecialFunctions.Exponential

open Finset MeasureTheory Filter Real
open scoped ContDiff Topology

namespace P61.Base.SeedDecay
noncomputable section

variable {f : ℝ → ℂ} {H C ρ a b : ℝ}

theorem integrable_line (hf : gevrey H f C) (hr : ∀ x, f x ≠ 0 → |x| < 1/2)
    (z : ℝ) : Integrable (fun x => f x * e (z*x)) := by
  have hc : Continuous (fun x : ℝ => f x * e (z*x)) :=
    hf.smooth.continuous.mul (by unfold e; fun_prop)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1/2 : ℝ)) (b := 1/2)) ?_)
  intro x hx
  exact abs_le.mp (hr _ (fun h => hx (by simp [h]))).le

private theorem weight_eq (hH : 0 < H) (z : ℝ) (j : ℕ) :
    ((√(2 * π * |z| / H)) ^ j / (j.factorial : ℝ)) ^ 2 =
      (2 * π * |z|) ^ j / gevreyWeight H j := by
  rw [div_pow, ← pow_mul, Nat.mul_comm j, pow_mul, sq_sqrt (by positivity),
    div_pow, div_div, gevreyWeight]

theorem interval_moment_sum (hf : gevrey H f C) (hab : a ≤ b) (z : ℝ)
    (he : ∀ j, iteratedDeriv j f b * e (z*b) = iteratedDeriv j f a * e (z*a)) (N : ℕ) :
    ‖∫ x in a..b, f x * e (z*x)‖ *
      (∑ j ∈ range (N+1), ((√(2 * π * |z| / H)) ^ j / (j.factorial : ℝ)) ^ 2) ≤
      (b-a) * C := by
  let g (j : ℕ) (x : ℝ) := gevreyTerm H f x j
  have hc (j : ℕ) : Continuous (g j) :=
    (hf.smooth.continuous_iteratedDeriv j (by simp)).norm.div_const _
  have hm (j : ℕ) :
      ‖∫ x in a..b, f x * e (z*x)‖ * ((√(2 * π * |z| / H)) ^ j / (j.factorial : ℝ)) ^ 2 ≤
        ∫ x in a..b, g j x := by
    rw [weight_eq hf.pos, ← mul_div_assoc, ← interval_moment_eq hf a b z he]
    unfold g gevreyTerm
    rw [intervalIntegral.integral_div]
    refine div_le_div_of_nonneg_right ?_ (gevreyWeight_pos hf.pos j).le
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    simp only [norm_mul, norm_e, mul_one]
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (N+1), ∫ x in a..b, g j x := sum_le_sum fun j _ => hm j
    _ = ∫ x in a..b, ∑ j ∈ range (N+1), g j x := by
      rw [intervalIntegral.integral_finsetSum (f := g)
        (fun j _ => (hc j).intervalIntegrable _ _)]
    _ ≤ ∫ _ in a..b, C := intervalIntegral.integral_mono_on hab
      ((continuous_finsetSum _ (fun j _ => hc j)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _ => hf.bound x N)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

theorem sharp_of_sums {X Y u : ℝ} (hX : 0 ≤ X) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (h : ∀ N : ℕ, X * (∑ j ∈ range (N+1), (u ^ j / (j.factorial : ℝ)) ^ 2) ≤ Y) :
    X ≤ Y / (1 - ρ^2) * exp (-(2 * ρ * u)) := by
  have he : HasSum (fun j : ℕ => (ρ*u) ^ j / (j.factorial : ℝ)) (exp (ρ*u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hg := hasSum_geometric_of_lt_one (sq_nonneg ρ) (pow_lt_one₀ hρ hρ' (by decide : 2 ≠ 0))
  have hh : X * exp (ρ*u)^2 ≤ Y * (1-ρ^2)⁻¹ := by
    refine le_of_tendsto_of_tendsto ((he.tendsto_sum_nat.pow 2).const_mul X)
      (hg.tendsto_sum_nat.const_mul Y) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let S := range (N+1)
    let p (j : ℕ) : ℝ := u ^ j / j.factorial
    let q (j : ℕ) := ρ ^ j
    have hp : (∑ j ∈ S, (ρ*u) ^ j / (j.factorial : ℝ)) = ∑ j ∈ S, p j * q j := by
      refine sum_congr rfl fun j _ => ?_
      unfold p q
      rw [mul_pow]
      ring
    have hq : (∑ j ∈ S, (ρ^2) ^ j) = ∑ j ∈ S, (q j)^2 := by
      refine sum_congr rfl fun j _ => ?_
      unfold q
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    change X * (∑ j ∈ S, (ρ*u) ^ j / (j.factorial : ℝ)) ^ 2 ≤ Y * ∑ j ∈ S, (ρ^2) ^ j
    rw [hp, hq]
    refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq S p q) hX).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h N) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _),
    show 2 * ρ * u = ρ*u + ρ*u by ring, exp_add, ← sq, div_eq_mul_inv]
  exact hh

theorem sharp_interval (hf : gevrey H f C) (hab : a ≤ b) (z : ℝ)
    (he : ∀ j, iteratedDeriv j f b * e (z*b) = iteratedDeriv j f a * e (z*a))
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ‖∫ x in a..b, f x * e (z*x)‖ ≤
      (b-a) * C / (1 - ρ^2) * exp (-(2 * ρ * √(2 * π * |z| / H))) :=
  sharp_of_sums (norm_nonneg _) hρ hρ' (interval_moment_sum hf hab z he)

theorem sharp_supported (hf : gevrey H f C) (hab : a ≤ b)
    (hr : ∀ x, f x ≠ 0 → x ∈ Set.Icc a b) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (z : ℝ) :
    ‖∫ x, f x * e (z*x)‖ ≤
      (b-a) * C / (1 - ρ^2) * exp (-(2 * ρ * √(2 * π * |z| / H))) := by
  have hd (j : ℕ) {s : Set ℝ} (hs : IsOpen s) (hs' : ∀ x ∈ s, f x = 0) :
      Set.EqOn (iteratedDeriv j f) (fun _ => 0) (closure s) := by
    refine Set.EqOn.closure ?_ (hf.smooth.continuous_iteratedDeriv j (by simp)) continuous_const
    intro x hx
    have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hs.mem_nhds hx] with y hy using hs' y hy
    rw [he.iteratedDeriv_eq j]
    simp
  have ha (j : ℕ) : iteratedDeriv j f a = 0 :=
    hd j (s := Set.Iio a) isOpen_Iio
      (fun x hx => by_contra fun hn => (not_lt_of_ge (hr x hn).1) hx)
      (by simp [closure_Iio])
  have hb (j : ℕ) : iteratedDeriv j f b = 0 :=
    hd j (s := Set.Ioi b) isOpen_Ioi
      (fun x hx => by_contra fun hn => (not_lt_of_ge (hr x hn).2) hx)
      (by simp [closure_Ioi])
  have ht := sharp_interval hf hab z (fun j => by rw [ha, hb, zero_mul, zero_mul]) hρ hρ'
  rw [intervalIntegral.integral_eq_integral_of_support_subset] at ht
  · exact ht
  · intro x hx
    have hx' : f x ≠ 0 := fun h => hx (by simp [h])
    have hne : a ≠ x := by
      intro h
      apply hx'
      rw [← h]
      simpa using ha 0
    exact ⟨lt_of_le_of_ne (hr x hx').1 hne, (hr x hx').2⟩

theorem sharp_line (hf : gevrey H f C) (hr : ∀ x, f x ≠ 0 → |x| < 1/2)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (z : ℝ) :
    ‖∫ x, f x * e (z*x)‖ ≤ C / (1 - ρ^2) * exp (-(2 * ρ * √(2 * π * |z| / H))) := by
  simpa only [show (1:ℝ)/2 - -(1/2) = 1 by norm_num, one_mul] using
    sharp_supported hf (by norm_num : -(1/2 : ℝ) ≤ 1/2)
      (fun x hx => abs_le.mp (hr x hx).le) hρ hρ' z

theorem sharp_periodic (hf : gevrey H f C) (hp : Function.Periodic f 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (k : ℤ) :
    ‖∫ x in (0:ℝ)..1, f x * e (k*x)‖ ≤
      C / (1 - ρ^2) * exp (-(2 * ρ * √(2 * π * |(k:ℝ)| / H))) := by
  have he (j : ℕ) : iteratedDeriv j f 1 * e (k*1) = iteratedDeriv j f 0 * e (k*0) := by
    have h := iteratedDeriv_comp_add_const j f 1
    rw [show (fun t => f (t+1)) = f from funext hp] at h
    have h' := congrFun h 0
    simp only [zero_add] at h'
    rw [← h', mul_one, mul_zero, e_int, show e 0 = 1 by simp [e]]
  simpa only [sub_zero, one_mul] using sharp_interval hf zero_le_one k he hρ hρ'

theorem gevrey_wave (hH : 0 < H) (z : ℝ) :
    gevrey H (fun x => e (z*x)) (exp (2 * √(2 * π * |z| / H))) := by
  let A := ((2 * π * z : ℝ) : ℂ) * Complex.I
  have hA : ‖A‖ = 2 * π * |z| := by
    rw [show A = ((2 * π * z : ℝ) : ℂ) * Complex.I by rfl,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  have hd (x : ℝ) : HasDerivAt (fun y => e (z*y)) (e (z*x) * A) x := by
    have h := (((hasDerivAt_id' x).const_mul z).const_mul (2 * π)).ofReal_comp
    unfold e A
    simpa only [mul_one] using (h.mul_const Complex.I).cexp
  have hi (j : ℕ) : iteratedDeriv j (fun x => e (z*x)) = fun x => e (z*x) * A ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      rw [((hd x).mul_const (A ^ j)).deriv, pow_succ]
      ring
  have hs : ContDiff ℝ ∞ (fun x => e (z*x)) := by
    unfold e
    exact (ContDiff.mul (Seed.ofReal_smooth_iff.mpr (by fun_prop)) contDiff_const).cexp
  refine ⟨hH, hs, fun x N => ?_⟩
  let u := √(2 * π * |z| / H)
  let p (j : ℕ) := u ^ j / (j.factorial : ℝ)
  have hp (j : ℕ) : 0 ≤ p j := by unfold p u; positivity
  have he : HasSum p (exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ht : (∑ j ∈ range (N+1), p j) ≤ exp u :=
    (he.summable.sum_le_tsum _ (fun j _ => hp j)).trans_eq he.tsum_eq
  calc
    _ = ∑ j ∈ range (N+1), (p j)^2 := by
      refine sum_congr rfl fun j _ => ?_
      unfold gevreyTerm p u
      rw [hi, norm_mul, norm_e, one_mul, norm_pow, hA, weight_eq hH]
    _ ≤ (∑ j ∈ range (N+1), p j)^2 :=
      sum_sq_le_sq_sum_of_nonneg (fun j _ => hp j)
    _ ≤ (exp u)^2 := pow_le_pow_left₀ (sum_nonneg fun j _ => hp j) ht _
    _ = exp (2*u) := by rw [two_mul, exp_add, sq]

theorem gevrey_wave_scaled (B : Base) {τ : ℝ} (hτ : 0 < τ) (i : ℕ × ℤ) :
    gevrey (13 * π / τ^2) (fun x => e (B.lam i / B.q * x))
      (exp (124 * (τ * √(B.mass i) / 128))) := by
  have hq := B.q_pos
  have hm : 0 ≤ B.mass i := abs_nonneg _
  refine (gevrey_wave (by positivity) _).mono (exp_le_exp.mpr ?_)
  rw [abs_div, abs_of_pos hq]
  change 2 * √(2 * π * (B.mass i / B.q) / (13 * π / τ^2)) ≤ _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), mul_pow, div_pow, mul_pow τ, sq_sqrt hm]
  have h : 8 / (13 * B.q) ≤ (31 / 32 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [B.hq₁]
  calc
    _ = 8 / (13 * B.q) * (τ ^ 2 * B.mass i) := by
      have hπ := Real.pi_pos
      field_simp
      ring
    _ ≤ (31 / 32 : ℝ) ^ 2 * (τ ^ 2 * B.mass i) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end
end P61.Base.SeedDecay
