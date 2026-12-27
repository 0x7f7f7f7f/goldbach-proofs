import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedDecay
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedGevrey
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartComplex

open Finset MeasureTheory Filter Real
open scoped ContDiff Topology

namespace P61.Base.SeedDecay
noncomputable section

variable {f : ℝ → ℂ} {H C T D a b z : ℝ}

private theorem wave_cont (z : ℝ) : Continuous (fun x : ℝ => e (z*x)) := by
  unfold e
  fun_prop

private def slope (z : ℝ) := ((2 * π * z : ℝ) : ℂ) * Complex.I

private theorem wave_deriv (z x : ℝ) :
    HasDerivAt (fun y => e (z*y)) (e (z*x) * slope z) x := by
  have h := (((hasDerivAt_id' x).const_mul z).const_mul (2 * π)).ofReal_comp
  unfold e slope
  simpa only [mul_one] using (h.mul_const Complex.I).cexp

private theorem norm_slope (z : ℝ) : ‖slope z‖ = 2 * π * |z| := by
  rw [slope, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]

private theorem ibp_step (hs : ContDiff ℝ ∞ f) (n : ℕ)
    (he : iteratedDeriv n f b * e (z*b) = iteratedDeriv n f a * e (z*a)) :
    (∫ x in a..b, iteratedDeriv (n+1) f x * e (z*x)) =
    -((∫ x in a..b, iteratedDeriv n f x * e (z*x)) * slope z) := by
  have hd (x : ℝ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iff_iteratedDeriv.mp hs).2 n (ENat.natCast_lt_top n) x).hasDerivAt
  have hc (j : ℕ) : Continuous (fun x => iteratedDeriv j f x * e (z*x)) :=
    (hs.continuous_iteratedDeriv j (by simp)).mul (wave_cont z)
  have hh (x : ℝ) : HasDerivAt (fun y => iteratedDeriv n f y * e (z*y))
      (iteratedDeriv (n+1) f x * e (z*x) + iteratedDeriv n f x * e (z*x) * slope z) x := by
    rw [mul_assoc (iteratedDeriv n f x)]
    exact (hd x).mul (wave_deriv z x)
  have hc' : Continuous (fun x => iteratedDeriv n f x * e (z*x) * slope z) :=
    (hc n).mul (continuous_const (y := slope z))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => hh t) (((hc (n+1)).add hc').intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((hc (n+1)).intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _), intervalIntegral.integral_mul_const, he, sub_self] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem interval_moment_eq (hf : gevrey H f C) (a b z : ℝ)
    (he : ∀ n, iteratedDeriv n f b * e (z*b) = iteratedDeriv n f a * e (z*a)) (j : ℕ) :
    ‖∫ x in a..b, iteratedDeriv j f x * e (z*x)‖ =
      ‖∫ x in a..b, f x * e (z*x)‖ * (2 * π * |z|)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ibp_step hf.smooth j (he j), norm_neg, norm_mul, norm_slope, ih, pow_succ, mul_assoc]

theorem interval_moment (hf : gevrey H f C) (a b z : ℝ)
    (he : ∀ n, iteratedDeriv n f b * e (z*b) = iteratedDeriv n f a * e (z*a)) (n : ℕ) :
    ‖∫ x in a..b, f x * e (z*x)‖ * (2 * π * |z|)^n ≤ |b-a| * C * gevreyWeight H n := by
  rw [← interval_moment_eq hf a b z he n, mul_assoc, mul_comm |b-a|]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  rw [norm_mul, norm_e, mul_one]
  exact hf.deriv_le x n

theorem line_moment (hf : gevrey H f C) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ x, f x ≠ 0 → |x| ≤ R) (z : ℝ) (n : ℕ) :
    ‖∫ x, f x * e (z*x)‖ * (2 * π * |z|)^n ≤ 2*(R+1) * C * gevreyWeight H n := by
  have hz (x : ℝ) (hx : R < |x|) (j : ℕ) : iteratedDeriv j f x = 0 := by
    have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact by_contra fun h => (not_lt_of_ge (hr y h)) hy
    rw [he.iteratedDeriv_eq j]
    simp
  have hb : ∀ j, iteratedDeriv j f (R+1) * e (z*(R+1)) =
      iteratedDeriv j f (-(R+1)) * e (z*(-(R+1))) := by
    intro j
    have hp : R < |R+1| := by rw [abs_of_pos (by positivity)]; linarith
    rw [hz _ hp, hz _ (by rw [abs_neg]; exact hp), zero_mul, zero_mul]
  have h := interval_moment hf _ _ _ hb n
  rw [intervalIntegral.integral_eq_integral_of_support_subset,
    show |R+1 - -(R+1)| = 2*(R+1) by rw [abs_of_pos (by linarith)]; ring] at h
  · exact h
  · intro x hx
    have hx' : f x ≠ 0 := fun h => hx (by simp [h])
    obtain ⟨hl, hu⟩ := abs_le.mp (hr x hx')
    exact ⟨by linarith, by linarith⟩

theorem periodic_moment (hf : gevrey H f C) (hp : Function.Periodic f 1)
    (k : ℤ) (n : ℕ) :
    ‖∫ x in (0:ℝ)..1, f x * e (k*x)‖ * (2 * π * |(k:ℝ)|)^n ≤ C * gevreyWeight H n := by
  have he (j : ℕ) : iteratedDeriv j f 1 * e (k*1) = iteratedDeriv j f 0 * e (k*0) := by
    have h := iteratedDeriv_comp_add_const j f 1
    rw [show (fun t => f (t+1)) = f from funext hp] at h
    have h' := congrFun h 0
    simp only [zero_add] at h'
    rw [← h', mul_one, mul_zero, e_int, show e 0 = 1 by simp [e]]
  simpa only [sub_zero, abs_one, one_mul] using interval_moment hf _ _ _ he n

private theorem wave_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ x in (0:ℝ)..1, e (k*x)) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => wave_deriv k t)
    (((wave_cont k).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, mul_one, mul_zero, e_int,
    show e 0 = 1 by simp [e], sub_self] at h
  have hn : slope k ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_slope]
    have : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    positivity
  exact (mul_eq_zero.mp h).resolve_right hn

open Seed

private theorem tiles (g : ℝ → ℂ) (hc : Continuous g)
    (hr : ∀ x, g x ≠ 0 → |x| ≤ 7) :
    (∫ x, g x) = ∫ x in (0:ℝ)..1,
      ((∑ m ∈ range 8, g (x+m)) + ∑ m ∈ range 8, g (x-((m:ℝ)+1))) := by
  have hc₁ (m : ℕ) : Continuous (fun x : ℝ => g (x+m)) :=
    hc.comp (continuous_id.add_const _)
  have hc₂ (m : ℕ) : Continuous (fun x : ℝ => g (x-((m:ℝ)+1))) :=
    hc.comp (continuous_id.sub continuous_const)
  have h₁ (m : ℕ) :
      (∫ x in (0:ℝ)..1, g (x+m)) = ∫ x in (m:ℝ)..↑(m+1), g x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, Nat.cast_add, Nat.cast_one, add_comm]
  have h₂ (m : ℕ) :
      (∫ x in (0:ℝ)..1, g (x-((m:ℝ)+1))) = -(∫ x in -(m:ℝ)..-↑(m+1), g x) := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, Nat.cast_add, Nat.cast_one,
      show (1:ℝ) - (m+1) = -m by ring, intervalIntegral.integral_symm]
  rw [intervalIntegral.integral_add
    ((continuous_finsetSum _ (fun m _ => hc₁ m)).intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun m _ => hc₂ m)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun m : ℕ => fun x : ℝ => g (x+m))
      (fun m _ => (hc₁ m).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun m : ℕ => fun x : ℝ => g (x-((m:ℝ)+1)))
      (fun m _ => (hc₂ m).intervalIntegrable _ _)]
  simp only [h₁, h₂, sum_neg_distrib]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m:ℝ))
      (fun _ _ => hc.intervalIntegrable _ _),
    intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => -(m:ℝ))
      (fun _ _ => hc.intervalIntegrable _ _), Nat.cast_zero, neg_zero,
    ← intervalIntegral.integral_symm, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  obtain ⟨hl, hu⟩ := abs_le.mp (hr x hx)
  norm_num
  exact ⟨by linarith, by linarith⟩

theorem period_fourier {u : ℝ → ℝ} (hr : Radius u 7) (he : ∀ x, u (-x) = u x)
    (hc : Continuous u) (k : ℤ) :
    (∫ x, (u x : ℂ) * e (k*x)) =
      ∫ x in (0:ℝ)..1, (period 1 u x : ℂ) * e (k*x) := by
  let g := fun x : ℝ => (u x : ℂ) * e (k*x)
  have hgc : Continuous g := (Complex.continuous_ofReal.comp hc).mul (wave_cont k)
  have hgr (x : ℝ) (hx : g x ≠ 0) : |x| ≤ 7 :=
    hr x (fun h => hx (by simp [g, h]))
  rw [tiles g hgc hgr]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  intro x hx
  have h₁ (m : ℕ) : g (x+m) = (u (x + m*1) : ℂ) * e (k*x) := by
    have hs : e (k * (x+m)) = e (k*x) := by
      rw [add_comm x]
      simpa using e_int_shift k (m:ℤ) x
    simp only [g, hs, mul_one]
  have h₂ (m : ℕ) : g (x-((m:ℝ)+1)) = (u (1-x + m*1) : ℂ) * e (k*x) := by
    have hs : e (k * (x-((m:ℝ)+1))) = e (k*x) := by
      rw [sub_eq_add_neg, add_comm x]
      simpa using e_int_shift k (-((m:ℤ)+1)) x
    unfold g
    rw [hs, show x-((m:ℝ)+1) = -(1-x + m*1) by ring, he]
  dsimp only
  rw [period_finite hr hx, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
  rw [add_mul, sum_mul, sum_mul]
  simp only [h₁, h₂]

variable {B : Base} {v : ℝ → ℝ}

theorem two_fourier (p : Prepared B v) {k : ℤ} (hk : k ≠ 0) :
    (∫ x, (two B v x : ℂ) * e (k*x)) =
      ∫ x in (0:ℝ)..1, (twoError B v x : ℂ) * e (k*x) := by
  have hr : Radius (two B v) 7 := p.two_radius.mono (by norm_num)
  have hc : Continuous (fun x => (period 1 (two B v) x : ℂ) * e (k*x)) :=
    (Complex.continuous_ofReal.comp (period_smooth hr p.two_smooth).continuous).mul (wave_cont k)
  rw [period_fourier hr p.two_even p.two_smooth.continuous]
  simp only [twoError, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    ((wave_cont k).intervalIntegrable _ _), wave_zero hk, sub_zero]

theorem two_moment (p : Prepared B v) (hg : gevrey H (fun x => (twoError B v x : ℂ)) C)
    {k : ℤ} (hk : k ≠ 0) (n : ℕ) :
    ‖∫ x, (two B v x : ℂ) * e (k*x)‖ * (2 * π * |(k:ℝ)|)^n ≤ C * gevreyWeight H n := by
  rw [two_fourier p hk]
  exact periodic_moment hg (fun x => congrArg Complex.ofReal (p.twoError_spec.1 x)) k n

variable {L : ℕ} {i : ℕ × ℤ} {U : ℝ}

private theorem line_three (hf : gevrey H f C) (hr : ∀ x, f x ≠ 0 → |x| ≤ 3)
    (z : ℝ) (n : ℕ) :
    ‖∫ x, f x * e (z*x)‖ * (2 * π * |z|)^n ≤ 8 * C * gevreyWeight H n := by
  simpa only [show (2:ℝ)*(3+1) = 8 by norm_num] using
    line_moment hf (by norm_num : (0:ℝ) ≤ 3) hr z n

theorem moments_two (p : Prepared B v)
    (hg : gevrey H (fun x => (twoError B v x : ℂ)) (D * B.α⁻¹ ^ 2))
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (ht : ∀ k : ℤ, ∃ f : ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (T * B.α⁻¹ ^ 2 * |(k:ℝ)|) ∧
      B.blockCoeff v (kernel B v) 0 L (0,k) =
        (∫ x, (two B v x : ℂ) * e (k*x)) + ∫ x, f x * e (k*x))
    (hl : ∃ f : ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (U * (1 + B.mass i)) ∧
      B.blockCoeff v (kernel B v) 0 L i = ∫ x, f x * e (B.lam i*x))
    (hi : i.2 ≠ 0) :
    Moments B H (D + 8*T + 8*U) 2 i ‖B.blockCoeff v (kernel B v) 0 L i‖ := by
  intro n
  rw [mul_assoc _ (H^n), ← gevreyWeight]
  have hn := (gevreyWeight_pos hg.pos n).le
  rcases i with ⟨j,k⟩
  cases j with
  | zero =>
    obtain ⟨f, hr, hf, he⟩ := ht k
    rw [he]
    simp only [mass, lam, pow_zero, one_mul, ite_true]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    refine (add_le_add (two_moment p hg hi n) (line_three hf hr k n)).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hn
    calc
      _ ≤ (D + 8*T) * (B.α⁻¹ ^ 2 * (1 + |(k:ℝ)|)) := by
        linarith only [show 0 ≤ D * B.α⁻¹ ^ 2 * |(k:ℝ)| by positivity,
          show 0 ≤ T * B.α⁻¹ ^ 2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hU]) (by positivity)
  | succ j =>
    obtain ⟨f, hr, hf, he⟩ := hl
    rw [he]
    simp only [Nat.succ_ne_zero, ite_false, one_mul]
    refine (line_three hf hr _ n).trans ?_
    rw [← mul_assoc 8]
    apply mul_le_mul_of_nonneg_right _ hn
    exact mul_le_mul_of_nonneg_right (by linarith only [hD, hT])
      (add_nonneg zero_le_one (abs_nonneg _))

end
end P61.Base.SeedDecay
