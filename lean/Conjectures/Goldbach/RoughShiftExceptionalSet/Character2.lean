import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Character1

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Goldbach.FrontierSqrtModulusArcBand。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

namespace SqrtBandGRH
open MeasureTheory Filter

theorem smErr_mult_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ a b : ℝ),
      1 / 2 < σ → σ ≤ 3 / 4 → 0 < η → η ≤ 1 → 0 < θ → θ ≤ 1 / 2 → a ≤ b → 4 ≤ Real.exp a →
      ∫ u in a..b, ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          Real.exp (-(2 * σ * u)) ≤
        C * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 / (σ - 1 / 2) ^ 2 := by
  obtain ⟨C, hC, hsq⟩ := lineG_sq_integral_le
  refine ⟨C, hC, ?_⟩
  intro q _ χ σ η θ a b hσ hσ1 hη hη1 hθ hθ1 hab ha
  obtain ⟨hint2, hbound⟩ := hsq q χ σ η θ hσ hσ1 hη hη1 hθ hθ1
  have hint := lineG_integrable χ σ η θ hσ hσ1 hη hθ (by linarith)
  have hF := fourier_sq_interval_le (lineG χ σ η θ) hint hint2 a b hab
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcongr : ∀ u ∈ Set.uIcc a b,
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          Real.exp (-(2 * σ * u)) =
        (1 / (2 * Real.pi)) ^ 2 * ‖fourierLine (lineG χ σ η θ) u‖ ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu2 : 2 ≤ (1 - θ) * Real.exp u := by
      have h1 : Real.exp a ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
      nlinarith
    rw [smErr_diff_eq_fourier χ σ η θ u hσ hσ1 hη hθ (by linarith) hu2, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow]
    have hexp : Real.exp (σ * u) ^ 2 * Real.exp (-(2 * σ * u)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h0 : ((2 : ℕ) : ℝ) * (σ * u) + -(2 * σ * u) = 0 := by push_cast; ring
      rw [h0, Real.exp_zero]
    calc _ = (1 / (2 * Real.pi)) ^ 2 * ‖fourierLine (lineG χ σ η θ) u‖ ^ 2 *
          (Real.exp (σ * u) ^ 2 * Real.exp (-(2 * σ * u))) := by ring
      _ = _ := by rw [hexp, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hI : 0 ≤ ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 := integral_nonneg (fun t => by positivity)
  calc (1 / (2 * Real.pi)) ^ 2 * ∫ u in a..b, ‖fourierLine (lineG χ σ η θ) u‖ ^ 2
      ≤ (1 / (2 * Real.pi)) ^ 2 * (2 * Real.pi * ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ = (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 := by field_simp
    _ ≤ 1 * ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hI
        rw [div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
    _ ≤ _ := by rw [one_mul]; exact hbound


theorem smErr_continuousOn_aux1 (η : ℝ) (hη : 0 < η) (t : ℝ) :
    ContinuousOn (fun x : ℝ => GoldbachSmoothing.cutoff x (η * x) t) (Set.Ioi 0) := by
  unfold GoldbachSmoothing.cutoff GoldbachSmoothing.triangle
  refine ContinuousOn.div₀ (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
  exact Complex.ofReal_ne_zero.mpr (mul_pos hη (Set.mem_Ioi.mp hx)).ne'

theorem smErr_continuousOn {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℝ) (hη : 0 < η) :
    ContinuousOn (fun x : ℝ => smErr χ η x) (Set.Ioi 0) := by
  intro x0 hx0
  have h0 : (0 : ℝ) < x0 := hx0
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * x0 * (1 + η))
  have hF : ContinuousOn (fun x : ℝ => (∑ k ∈ Finset.range N,
      GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x (η * x) k) -
      Goldbach.principalFlag χ * ((x + η * x / 2 : ℝ) : ℂ)) (Set.Ioi 0) := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun k _ => ?_)
      (Continuous.continuousOn (by fun_prop))
    exact ContinuousOn.mul continuousOn_const (smErr_continuousOn_aux1 η hη k)
  refine ((hF.continuousAt (Ioi_mem_nhds h0)).congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds h0 (by linarith : x0 < 2 * x0)] with x hx
  have hp : 0 < η * x := mul_pos hη hx.1
  have hm : x * (1 + η) ≤ 2 * x0 * (1 + η) :=
    mul_le_mul_of_nonneg_right hx.2.le (by linarith)
  have hs : (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k *
      GoldbachSmoothing.cutoff x (η * x) k) = ∑ k ∈ Finset.range N,
      GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x (η * x) k := by
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hz : GoldbachSmoothing.cutoff x (η * x) (k : ℝ) = 0 :=
      GoldbachSmoothing.cutoff_eq_zero hp.le (by linarith)
    rw [hz, mul_zero]
  simp only [smErr, hs, GoldbachSmoothing.kernel_at_one hp]

theorem smErr_sub_errTw {q : ℕ} (χ : DirichletCharacter ℂ q) (η x : ℝ) (hη : 0 < η) (hx : 1 ≤ x)
    (hηx : η * x ≤ 1) :
    ‖smErr χ η x - errTw χ x‖ ≤ Real.log (x + 1) + 1 := by
  have hx0 : 0 < x := by linarith
  have hh : 0 < η * x := mul_pos hη hx0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌊x⌋₊ = N := ⟨_, rfl⟩
  have hNx : (N : ℝ) ≤ x := by rw [← hN]; exact Nat.floor_le hx0.le
  have hxN : x < (N : ℝ) + 1 := by rw [← hN]; exact Nat.lt_floor_add_one x
  have hfin : (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff x (η * x) k) =
      ∑ k ∈ Finset.range (N + 1 + 1), GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff x (η * x) k := by
    apply tsum_eq_sum
    intro k hk
    have hk2 : N + 2 ≤ k := by
      rw [Finset.mem_range] at hk
      omega
    have hkR : (N : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk2
    have hle : x + η * x ≤ (k : ℝ) := by linarith
    rw [GoldbachSmoothing.cutoff_eq_zero hh.le hle, mul_zero]
  have hbelow : (∑ k ∈ Finset.range (N + 1), GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff x (η * x) k) =
      ∑ k ∈ Finset.range (N + 1), GoldbachSmoothing.twistedCoefficient χ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    rw [GoldbachSmoothing.cutoff_eq_one hh (hkR.trans hNx), mul_one]
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hcoef : ‖GoldbachSmoothing.twistedCoefficient χ (N + 1)‖ ≤ Real.log (x + 1) := by
    change ‖χ ((N + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (N + 1) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc _ ≤ 1 * ArithmeticFunction.vonMangoldt (N + 1) :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
          simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := Real.log_le_log (by positivity) (by push_cast; linarith)
  have hker : GoldbachSmoothing.kernel x (η * x) 1 = ((x + η * x / 2 : ℝ) : ℂ) :=
    GoldbachSmoothing.kernel_at_one hh
  have hdecomp : smErr χ η x - errTw χ x =
      GoldbachSmoothing.twistedCoefficient χ (N + 1) *
          GoldbachSmoothing.cutoff x (η * x) ((N + 1 : ℕ) : ℝ) -
        Goldbach.principalFlag χ * ((η * x / 2 : ℝ) : ℂ) := by
    unfold smErr errTw
    rw [hN, hfin, Finset.sum_range_succ, hbelow, hker]
    push_cast
    ring
  rw [hdecomp]
  calc _ ≤ ‖GoldbachSmoothing.twistedCoefficient χ (N + 1) *
          GoldbachSmoothing.cutoff x (η * x) ((N + 1 : ℕ) : ℝ)‖ +
        ‖Goldbach.principalFlag χ * ((η * x / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ Real.log (x + 1) * 1 + 1 * 1 := by
        apply add_le_add
        · rw [norm_mul]
          exact mul_le_mul hcoef (GoldbachSmoothing.norm_cutoff_le_one x hh _) (norm_nonneg _)
            (Real.log_nonneg (by linarith))
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul hflag (by linarith) (by positivity) zero_le_one
    _ = _ := by ring

theorem errTw_step_aux {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ a + 1) (hbm : b ≤ (m : ℝ) + 1) :
    ‖errTw χ b - errTw χ a‖ ≤ Real.log ((m : ℝ) + 1) + 1 := by
  have hF : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have h1 : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have h2 : ⌊b⌋₊ ≤ ⌊a⌋₊ + 1 := by
    rw [← Nat.floor_add_one ha]
    exact Nat.floor_le_floor hb
  have h3 : ⌊b⌋₊ ≤ m + 1 := by
    have h := Nat.floor_le_floor hbm
    rwa [Nat.floor_add_one (Nat.cast_nonneg m), Nat.floor_natCast] at h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : ‖Goldbach.principalFlag χ * ((b : ℂ) - (a : ℂ))‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    calc ‖Goldbach.principalFlag χ‖ * (b - a) ≤ 1 * (b - a) :=
          mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr hab)
      _ ≤ 1 := by linarith
  have hT : ∀ k : ℕ, ‖GoldbachSmoothing.twistedCoefficient χ k‖ ≤ Real.log (k : ℝ) := by
    intro k
    have h0 : GoldbachSmoothing.twistedCoefficient χ k =
        χ (k : ZMod q) * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := rfl
    rw [h0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k ≤ 1 * Real.log (k : ℝ) :=
          mul_le_mul (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_le_log
            ArithmeticFunction.vonMangoldt_nonneg zero_le_one
      _ = Real.log (k : ℝ) := one_mul _
  rcases Nat.lt_or_ge ⌊a⌋₊ ⌊b⌋₊ with h | h
  · have he : ⌊b⌋₊ = ⌊a⌋₊ + 1 := by omega
    have hc : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      have hc' : ⌊a⌋₊ + 1 ≤ m + 1 := by omega
      exact_mod_cast hc'
    have hpos : (0 : ℝ) < ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hT' := (hT (⌊a⌋₊ + 1)).trans (Real.log_le_log hpos hc)
    have hs : ∑ k ∈ Finset.range (⌊b⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k =
        (∑ k ∈ Finset.range (⌊a⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) +
          GoldbachSmoothing.twistedCoefficient χ (⌊a⌋₊ + 1) := by
      rw [he, Finset.sum_range_succ _ (⌊a⌋₊ + 1)]
    have hE : errTw χ b - errTw χ a = GoldbachSmoothing.twistedCoefficient χ (⌊a⌋₊ + 1) -
        Goldbach.principalFlag χ * ((b : ℂ) - (a : ℂ)) := by
      unfold errTw
      rw [hs]
      ring
    rw [hE]
    exact (norm_sub_le _ _).trans (by linarith)
  · have he : ⌊b⌋₊ = ⌊a⌋₊ := by omega
    have hE : errTw χ b - errTw χ a = -(Goldbach.principalFlag χ * ((b : ℂ) - (a : ℂ))) := by
      unfold errTw
      rw [he]
      ring
    rw [hE, norm_neg]
    linarith

theorem errTw_step {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) (x θ : ℝ) (hm : 1 ≤ m)
    (hx : (m : ℝ) ≤ x) (hx1 : x ≤ (m : ℝ) + 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖(errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))) - (errTw χ x - errTw χ ((1 - θ) * x))‖ ≤
      2 * Real.log ((m : ℝ) + 1) + 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have h1 := errTw_step_aux χ m (m : ℝ) x hm0 hx hx1 hx1
  have h2 := errTw_step_aux χ m ((1 - θ) * (m : ℝ)) ((1 - θ) * x)
    (mul_nonneg (by linarith) hm0) (mul_le_mul_of_nonneg_left hx (by linarith))
    (by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hx)])
    (by nlinarith [mul_nonneg hθ (hm0.trans hx)])
  have hE : (errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))) -
      (errTw χ x - errTw χ ((1 - θ) * x)) =
      (errTw χ ((1 - θ) * x) - errTw χ ((1 - θ) * (m : ℝ))) - (errTw χ x - errTw χ (m : ℝ)) := by
    ring
  rw [hE]
  exact (norm_sub_le _ _).trans (by linarith)

theorem mult_window_single_aux1 (A X Y S T : ℂ) (c1 c2 c3 : ℝ)
    (h1 : ‖A - (X - Y)‖ ≤ c1) (h2 : ‖S - X‖ ≤ c2) (h3 : ‖T - Y‖ ≤ c3) :
    ‖A‖ ≤ ‖S - T‖ + (c1 + c2 + c3) := by
  have h4 : ‖A‖ ≤ ‖A - (X - Y)‖ + ‖S - X‖ + ‖T - Y‖ + ‖S - T‖ := by
    calc ‖A‖ = ‖(A - (X - Y)) - (S - X) + (T - Y) + (S - T)‖ := by congr 1; ring
      _ ≤ ‖(A - (X - Y)) - (S - X) + (T - Y)‖ + ‖S - T‖ := norm_add_le _ _
      _ ≤ (‖(A - (X - Y)) - (S - X)‖ + ‖T - Y‖) + ‖S - T‖ := by
          have := norm_add_le ((A - (X - Y)) - (S - X)) (T - Y); linarith
      _ ≤ ((‖A - (X - Y)‖ + ‖S - X‖) + ‖T - Y‖) + ‖S - T‖ := by
          have := norm_sub_le (A - (X - Y)) (S - X); linarith
  linarith

theorem mult_window_single {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ) (m : ℕ)
    (hσ : 0 ≤ σ) (hη : 0 < η) (hηm : η * ((m : ℝ) + 1) ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hm : 4 ≤ m) :
    ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 ≤
      2 * ((m : ℝ) + 1) ^ (2 * σ + 1) *
          (∫ u in Real.log (m : ℝ)..Real.log ((m : ℝ) + 1),
            ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
              Real.exp (-(2 * σ * u))) +
        2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hab : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log hm0 (by linarith)
  have hθ0 : (0 : ℝ) < 1 - θ := by linarith
  have hc1 : Continuous (fun u : ℝ => smErr χ η (Real.exp u)) :=
    (smErr_continuousOn χ η hη).comp_continuous Real.continuous_exp (fun u => Real.exp_pos u)
  have hc2 : Continuous (fun u : ℝ => smErr χ η ((1 - θ) * Real.exp u)) :=
    (smErr_continuousOn χ η hη).comp_continuous (continuous_const.mul Real.continuous_exp)
      (fun u => mul_pos hθ0 (Real.exp_pos u))
  have hcF : Continuous (fun u : ℝ =>
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u))) :=
    ((hc1.sub hc2).norm.pow 2).mul (Real.continuous_exp.comp (by fun_prop))
  have hl1 : Real.log ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log hm1 (by linarith)
  have hpt : ∀ u ∈ Set.Icc (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 * Real.exp u ≤
        2 * ((m : ℝ) + 1) ^ (2 * σ + 1) *
          (‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
            Real.exp (-(2 * σ * u))) +
          2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 * Real.exp u := by
    intro u hu
    have hx : (m : ℝ) ≤ Real.exp u := by
      have h := Real.exp_le_exp.mpr hu.1
      rwa [Real.exp_log hm0] at h
    have hx1 : Real.exp u ≤ (m : ℝ) + 1 := by
      have h := Real.exp_le_exp.mpr hu.2
      rwa [Real.exp_log hm1] at h
    have hx2 : 2 ≤ (1 - θ) * Real.exp u := by
      have h : (1 / 2 : ℝ) * 4 ≤ (1 - θ) * Real.exp u :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
    have hx3 : (1 - θ) * Real.exp u ≤ Real.exp u := by
      nlinarith [mul_pos hθ (Real.exp_pos u)]
    have hηx : η * Real.exp u ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hx1 hη.le) hηm
    have hηx2 : η * ((1 - θ) * Real.exp u) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hx3 hη.le) hηx
    have h1 := errTw_step χ m (Real.exp u) θ (by omega) hx hx1 hθ.le (by linarith)
    have h2 := smErr_sub_errTw χ η (Real.exp u) hη (by linarith) hηx
    have h3 := smErr_sub_errTw χ η ((1 - θ) * Real.exp u) hη (by linarith) hηx2
    have hl2 : Real.log (Real.exp u + 1) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hl3 : Real.log ((1 - θ) * Real.exp u + 1) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have h4 := mult_window_single_aux1 _ _ _ _ _ _ _ _ h1 h2 h3
    have hd : 0 ≤ ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ := norm_nonneg _
    have hK : 0 ≤ 4 * Real.log ((m : ℝ) + 2) + 4 := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2)
      linarith
    have h5 : ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ≤
        ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ +
          (4 * Real.log ((m : ℝ) + 2) + 4) := by linarith
    have h6 : ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 ≤
        2 * ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 +
          2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 := by
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      nlinarith [sq_nonneg (‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ -
        (4 * Real.log ((m : ℝ) + 2) + 4))]
    have hexp : Real.exp u ≤ ((m : ℝ) + 1) ^ (2 * σ + 1) * Real.exp (-(2 * σ * u)) := by
      rw [Real.rpow_def_of_pos hm1, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * σ + 1) (sub_nonneg.mpr hu.2)]
    have h8 : ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 * Real.exp u ≤
        (2 * ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 +
          2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2) * Real.exp u :=
      mul_le_mul_of_nonneg_right h6 (Real.exp_pos u).le
    have h9 : ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 * Real.exp u ≤
        ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          (((m : ℝ) + 1) ^ (2 * σ + 1) * Real.exp (-(2 * σ * u))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith
  have hint1 : IntervalIntegrable (fun u : ℝ =>
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 * Real.exp u) volume
      (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)) :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ => 2 * ((m : ℝ) + 1) ^ (2 * σ + 1) *
      (‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u)))) volume (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)) :=
    (continuous_const.mul hcF).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun u : ℝ =>
      2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 * Real.exp u) volume
      (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)) :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hab hint1 (hint2.add hint3) hpt
  have hI : ∫ u in Real.log (m : ℝ)..Real.log ((m : ℝ) + 1), Real.exp u = 1 := by
    rw [integral_exp, Real.exp_log hm1, Real.exp_log hm0]; ring
  rw [intervalIntegral.integral_add hint2 hint3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI] at hmono
  linarith

theorem mult_window_discrete_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) (σ η θ : ℝ) (hη : 0 < η)
    (hθ1 : θ < 1) :
    Continuous (fun u : ℝ => ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
      Real.exp (-(2 * σ * u))) := by
  have hc := smErr_continuousOn χ η hη
  have h1 : Continuous (fun u : ℝ => smErr χ η (Real.exp u)) :=
    hc.comp_continuous Real.continuous_exp (fun u => Real.exp_pos u)
  have h2 : Continuous (fun u : ℝ => smErr χ η ((1 - θ) * Real.exp u)) :=
    hc.comp_continuous (continuous_const.mul Real.continuous_exp)
      (fun u => mul_pos (sub_pos.mpr hθ1) (Real.exp_pos u))
  exact ((h1.sub h2).norm.pow 2).mul (Real.continuous_exp.comp (by fun_prop))

theorem mult_window_discrete_aux2 (x : ℝ) (hx : 2 ≤ x) :
    0 < Real.log x ∧ 1 ≤ Real.log (4 * x) ∧ Real.log (4 * x) ≤ 3 * Real.log x ∧
      Real.log (8 * x) ≤ 4 * Real.log x ∧ Real.log (16 * x ^ 2) ≤ 6 * Real.log x ∧
      4 ≤ 6 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log (4 * x) = 2 * Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne', hlog4]
  have h8 : Real.log (8 * x) = 3 * Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne', hlog8]
  have h16 : Real.log (16 * x ^ 2) = 4 * Real.log 2 + 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hx0.ne'), Real.log_pow, hlog16]; norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem mult_window_discrete_aux3 (x B N σ : ℝ) (hx : 0 ≤ x) (hxB : x ≤ B) (hB : 0 < B)
    (hBN : B ≤ N) (hN : 1 ≤ Real.log N) (hσ : σ = 1 / 2 + 1 / (4 * Real.log N)) :
    x ^ (2 * σ + 1) ≤ 3 * B ^ 2 := by
  have hM : 0 < Real.log N := by linarith
  have hd : 0 < 1 / (4 * Real.log N) := one_div_pos.mpr (by linarith)
  have hlogB : Real.log B ≤ Real.log N := Real.log_le_log hB hBN
  calc x ^ (2 * σ + 1) ≤ B ^ (2 * σ + 1) := Real.rpow_le_rpow hx hxB (by linarith)
    _ = B ^ (2 : ℝ) * B ^ (1 / (2 * Real.log N)) := by
        rw [← Real.rpow_add hB]; congr 1; rw [hσ]; ring
    _ ≤ B ^ 2 * 3 := by
        rw [Real.rpow_two]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.rpow_def_of_pos hB]
        have h7 : Real.log B * (1 / (2 * Real.log N)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith)]; linarith
        calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h7
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    _ = 3 * B ^ 2 := by ring

theorem mult_window_discrete_aux4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n B m : ℕ)
    (σ η θ : ℝ) (hn : 2 ≤ n) (hB : B ≤ 4 * n) (hm : 4 ≤ m) (hmB : m < B)
    (hσ : σ = 1 / 2 + 1 / (4 * Real.log (4 * (n : ℝ)))) (hη : η = 1 / (8 * (n : ℝ)))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 ≤
      6 * (B : ℝ) ^ 2 * (∫ u in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ),
        ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          Real.exp (-(2 * σ * u))) + 968 * (Real.log (n : ℝ)) ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hL0, hM1, -, hL8, -, hL6⟩ := mult_window_discrete_aux2 (n : ℝ) hnR
  have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmBR : (m : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hmB
  have hBR : (B : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hB
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη8 : η * (8 * (n : ℝ)) = 1 := by rw [hη]; field_simp
  have hηm : η * ((m : ℝ) + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) hη0.le).trans hη8.le
  have hd : 0 < 1 / (4 * Real.log (4 * (n : ℝ))) := one_div_pos.mpr (by linarith)
  have hs := mult_window_single χ σ η θ m (by linarith) hη0 hηm hθ hθ1 hm
  have hint0 : 0 ≤ ∫ u in Real.log (m : ℝ)..Real.log ((m : ℝ) + 1),
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u)) :=
    intervalIntegral.integral_nonneg (Real.log_le_log (by linarith) (by linarith))
      (fun u _ => by positivity)
  have hrp := mult_window_discrete_aux3 ((m : ℝ) + 1) (B : ℝ) (4 * (n : ℝ)) σ (by linarith) hmBR
    (by linarith) hBR hM1 hσ
  have hlm : Real.log ((m : ℝ) + 2) ≤ 4 * Real.log (n : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith)).trans hL8
  have hlm0 : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h9 : (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 ≤ (22 * Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h13 := mul_le_mul_of_nonneg_right hrp hint0
  rw [Nat.cast_add_one]
  refine hs.trans ?_
  linarith only [h13, h9]

theorem mult_window_discrete_aux5 (C0 θ σ : ℝ) (n q : ℕ) (hC0 : 0 < C0) (hq0 : q ≠ 0)
    (hn : 2 ≤ n) (hq : q ≤ n) (hθ : 1 / (4 * (n : ℝ)) ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (hσ : σ = 1 / 2 + 1 / (4 * Real.log (4 * (n : ℝ)))) :
    C0 * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 / (σ - 1 / 2) ^ 2 ≤
      5184 * C0 * θ * (Real.log (n : ℝ)) ^ 4 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
  have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq
  obtain ⟨hL0, hM1, hM3, -, hL16, -⟩ := mult_window_discrete_aux2 (n : ℝ) hnR
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log (4 * (n : ℝ)) := ⟨_, rfl⟩
  rw [← hM] at hσ hM1 hM3
  rw [← hL] at hL0 hM3 hL16 ⊢
  have hMne : M ≠ 0 := by intro h; linarith
  have hσd : σ - 1 / 2 = 1 / (4 * M) := by rw [hσ]; ring
  have hlq0 : 0 ≤ Real.log (4 * (q : ℝ) / θ) := by
    apply Real.log_nonneg
    rw [one_le_div hθ0]; linarith
  have hlq : Real.log (4 * (q : ℝ) / θ) ≤ 6 * L := by
    have h1 : 4 * (q : ℝ) / θ ≤ 16 * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hθ0]
      have h2 : 1 ≤ θ * (4 * (n : ℝ)) := by rwa [div_le_iff₀ (by positivity)] at hθ
      have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      linarith only [h2', hqn]
    exact (Real.log_le_log (div_pos (by linarith) hθ0) h1).trans hL16
  have h4 : (Real.log (4 * (q : ℝ) / θ)) ^ 2 ≤ (6 * L) ^ 2 := pow_le_pow_left₀ hlq0 hlq 2
  have h5 : M ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (by linarith) hM3 2
  have h6 : C0 * θ * Real.log (4 * (q : ℝ) / θ) ^ 2 / (σ - 1 / 2) ^ 2 =
      C0 * θ * Real.log (4 * (q : ℝ) / θ) ^ 2 * (16 * M ^ 2) := by
    rw [hσd]; field_simp; ring
  rw [h6]
  calc C0 * θ * Real.log (4 * (q : ℝ) / θ) ^ 2 * (16 * M ^ 2)
      ≤ C0 * θ * (6 * L) ^ 2 * (16 * (3 * L) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) (by linarith)
          (by positivity) (by positivity)
    _ = 5184 * C0 * θ * L ^ 4 := by ring

theorem mult_window_discrete :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (A B : ℕ) (θ : ℝ),
      2 ≤ n → q ≤ n → 4 ≤ A → A ≤ B → B ≤ 4 * n → 1 / (4 * (n : ℝ)) ≤ θ → θ ≤ 1 / 2 →
      (∑ m ∈ Finset.Ico A B, ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤
        C * ((B : ℝ) ^ 2 * θ * (Real.log (n : ℝ)) ^ 4 +
          ((B : ℝ) - (A : ℝ)) * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨C0, hC0, hL2⟩ := smErr_mult_L2
  refine ⟨31104 * C0 + 968, by positivity, ?_⟩
  intro n q _ χ A B θ hn hq hA hAB hB hθ hθ1
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hAR : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hABR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  obtain ⟨hL0, hM1, -, -, -, -⟩ := mult_window_discrete_aux2 (n : ℝ) hnR
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 / 2 + 1 / (4 * Real.log (4 * (n : ℝ))) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (8 * (n : ℝ)) := ⟨_, rfl⟩
  have hd : 0 < 1 / (4 * Real.log (4 * (n : ℝ))) := one_div_pos.mpr (by linarith)
  have hd1 : 1 / (4 * Real.log (4 * (n : ℝ))) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hcont := mult_window_discrete_aux1 χ σ η θ hη0 (by linarith)
  have hIb := (hL2 q χ σ η θ (Real.log (A : ℝ)) (Real.log (B : ℝ)) (by linarith) (by linarith)
    hη0 hη1 hθ0 hθ1 (Real.log_le_log (by linarith) hABR)
    (by rw [Real.exp_log (by linarith)]; exact hAR)).trans
    (mult_window_discrete_aux5 C0 θ σ n q hC0 (NeZero.ne q) hn hq hθ hθ1 hσ)
  have hsum : (∑ m ∈ Finset.Ico A B, ∫ u in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ),
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u))) = ∫ u in Real.log (A : ℝ)..Real.log (B : ℝ),
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u)) :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => Real.log (k : ℝ)) hAB
      (fun k _ => hcont.intervalIntegrable _ _)
  have hpt := fun m (hm : m ∈ Finset.Ico A B) =>
    mult_window_discrete_aux4 χ n B m σ η θ hn hB (hA.trans (Finset.mem_Ico.mp hm).1)
      (Finset.mem_Ico.mp hm).2 hσ hη hθ0 hθ1
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  rw [← hL] at hIb hpt hL0 ⊢
  calc (∑ m ∈ Finset.Ico A B, ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2)
      ≤ ∑ m ∈ Finset.Ico A B, (6 * (B : ℝ) ^ 2 *
          (∫ u in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ),
            ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
              Real.exp (-(2 * σ * u))) + 968 * L ^ 2) := Finset.sum_le_sum hpt
    _ = 6 * (B : ℝ) ^ 2 * (∫ u in Real.log (A : ℝ)..Real.log (B : ℝ),
          ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
            Real.exp (-(2 * σ * u))) + ((B : ℝ) - (A : ℝ)) * (968 * L ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_sub hAB]
    _ ≤ 6 * (B : ℝ) ^ 2 * (5184 * C0 * θ * L ^ 4) + ((B : ℝ) - (A : ℝ)) * (968 * L ^ 2) := by
        have h14 := mul_le_mul_of_nonneg_left hIb (by positivity : (0 : ℝ) ≤ 6 * (B : ℝ) ^ 2)
        linarith only [h14]
    _ ≤ (31104 * C0 + 968) * ((B : ℝ) ^ 2 * θ * L ^ 4 + ((B : ℝ) - (A : ℝ)) * L ^ 2) := by
        have h10 : 0 ≤ (B : ℝ) ^ 2 * θ * L ^ 4 := by positivity
        have h11 : 0 ≤ ((B : ℝ) - (A : ℝ)) * L ^ 2 := mul_nonneg (by linarith) (by positivity)
        have h12 : 0 ≤ C0 * (((B : ℝ) - (A : ℝ)) * L ^ 2) := mul_nonneg hC0.le h11
        linarith only [h10, h12]


theorem errTw_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) :
    ‖errTw χ y‖ ≤ (|y| + 2) ^ 2 := by
  have hF : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hT : ∀ k : ℕ, ‖GoldbachSmoothing.twistedCoefficient χ k‖ ≤ (k : ℝ) := by
    intro k
    change ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have h3 : Real.log (k : ℝ) ≤ (k : ℝ) := Real.log_le_self (Nat.cast_nonneg k)
    have h4 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    calc ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k
        ≤ 1 * ArithmeticFunction.vonMangoldt k := mul_le_mul_of_nonneg_right h1 h4
      _ ≤ (k : ℝ) := by linarith
  have hN : ((⌊y⌋₊ : ℕ) : ℝ) ≤ |y| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; exact Nat.floor_le h
    · rw [Nat.floor_of_nonpos h, Nat.cast_zero]; exact abs_nonneg y
  have hS : ‖∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k‖ ≤
      ((⌊y⌋₊ : ℕ) + 1 : ℝ) * (⌊y⌋₊ : ℕ) := by
    calc ‖∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k‖
        ≤ ∑ k ∈ Finset.range (⌊y⌋₊ + 1), ‖GoldbachSmoothing.twistedCoefficient χ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (⌊y⌋₊ + 1), ((⌊y⌋₊ : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : k ≤ ⌊y⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact (hT k).trans (by exact_mod_cast hk')
      _ = ((⌊y⌋₊ : ℕ) + 1 : ℝ) * (⌊y⌋₊ : ℕ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hM : ‖Goldbach.principalFlag χ * (y : ℂ)‖ ≤ |y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Goldbach.principalFlag χ‖ * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hF (abs_nonneg y)
      _ = |y| := one_mul _
  have h0 : (0 : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ |y| := abs_nonneg y
  unfold errTw
  calc ‖(∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
        Goldbach.principalFlag χ * (y : ℂ)‖
      ≤ ‖∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k‖ +
        ‖Goldbach.principalFlag χ * (y : ℂ)‖ := norm_sub_le _ _
    _ ≤ ((⌊y⌋₊ : ℕ) + 1 : ℝ) * (⌊y⌋₊ : ℕ) + |y| := by linarith
    _ ≤ (|y| + 2) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (h0.trans hN)]

theorem errTw_sq_intervalIntegrable_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (fun y : ℝ => errTw χ y) := by
  show Measurable (fun y : ℝ =>
    (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
      Goldbach.principalFlag χ * (y : ℂ))
  exact ((measurable_from_nat (f := fun n : ℕ =>
    ∑ k ∈ Finset.range (n + 1), GoldbachSmoothing.twistedCoefficient χ k)).comp
      Nat.measurable_floor).sub (continuous_const.mul Complex.continuous_ofReal).measurable

theorem errTw_sq_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℂ)
    (α β a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => ‖c - errTw χ (α + β * v)‖ ^ 2) MeasureTheory.volume a b := by
  have hm : Measurable (fun v : ℝ => ‖c - errTw χ (α + β * v)‖ ^ 2) :=
    ((measurable_const.sub ((errTw_sq_intervalIntegrable_aux1 χ).comp
      (measurable_const.add (measurable_const.mul measurable_id)))).norm).pow_const 2
  obtain ⟨R, hR⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun v : ℝ => α + β * v) (by fun_prop)
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (‖c‖ + (R + 2) ^ 2) ^ 2) ?_
    hm.aestronglyMeasurable ?_
  · exact (measure_Ioc_lt_top (a := min a b) (b := max a b)).ne
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall ?_)
    intro v hv
    have h1 : |α + β * v| ≤ R := by
      have h := hR v (Set.uIoc_subset_uIcc hv)
      rwa [Real.norm_eq_abs] at h
    have h2 : ‖errTw χ (α + β * v)‖ ≤ (R + 2) ^ 2 :=
      (errTw_norm_le χ _).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have h3 : ‖c - errTw χ (α + β * v)‖ ≤ ‖c‖ + (R + 2) ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have h4 : ‖c - errTw χ (α + β * v)‖ ^ 2 ≤ (‖c‖ + (R + 2) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    show ‖‖c - errTw χ (α + β * v)‖ ^ 2‖ ≤ (‖c‖ + (R + 2) ^ 2) ^ 2
    rw [norm_pow, norm_norm]
    exact h4

theorem sv_average_aux0 (A B C : ℂ) : ‖A - B‖ ^ 2 ≤ 2 * ‖A - C‖ ^ 2 + 2 * ‖B - C‖ ^ 2 := by
  have t := norm_sub_le (A - C) (B - C)
  rw [sub_sub_sub_cancel_right] at t
  have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  nlinarith [sq_nonneg (‖A - C‖ - ‖B - C‖)]

theorem sv_average_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℂ) (x a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => ‖c - errTw χ (x - v)‖ ^ 2) MeasureTheory.volume a b := by
  have h := errTw_sq_intervalIntegrable χ c x (-1) a b
  have e : (fun v : ℝ => ‖c - errTw χ (x + -1 * v)‖ ^ 2) =
      fun v : ℝ => ‖c - errTw χ (x - v)‖ ^ 2 := by
    funext v
    rw [show x + -1 * v = x - v by ring]
  rwa [e] at h

theorem sv_average_aux2 {q : ℕ} (χ : DirichletCharacter ℂ q) (h x : ℝ) (hh : 0 ≤ h) :
    h * ‖errTw χ x - errTw χ (x - h)‖ ^ 2 ≤
      2 * (∫ v in (2 * h)..(3 * h), ‖errTw χ x - errTw χ (x - v)‖ ^ 2) +
      2 * (∫ v in h..(2 * h), ‖errTw χ (x - h) - errTw χ (x - h - v)‖ ^ 2) := by
  have h1 : h * ‖errTw χ x - errTw χ (x - h)‖ ^ 2 =
      ∫ v in (2 * h)..(3 * h), ‖errTw χ x - errTw χ (x - h)‖ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : (∫ v in h..(2 * h), ‖errTw χ (x - h) - errTw χ (x - h - v)‖ ^ 2) =
      ∫ v in (2 * h)..(3 * h), ‖errTw χ (x - h) - errTw χ (x - v)‖ ^ 2 := by
    have e := intervalIntegral.integral_comp_sub_right (a := 2 * h) (b := 3 * h)
      (fun v : ℝ => ‖errTw χ (x - h) - errTw χ (x - h - v)‖ ^ 2) h
    rw [show 2 * h - h = h by ring, show 3 * h - h = 2 * h by ring] at e
    rw [← e]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    show ‖errTw χ (x - h) - errTw χ (x - h - (v - h))‖ ^ 2 =
      ‖errTw χ (x - h) - errTw χ (x - v)‖ ^ 2
    rw [show x - h - (v - h) = x - v by ring]
  have i1 : IntervalIntegrable (fun v : ℝ => 2 * ‖errTw χ x - errTw χ (x - v)‖ ^ 2)
      MeasureTheory.volume (2 * h) (3 * h) := (sv_average_aux1 χ _ _ _ _).const_mul 2
  have i2 : IntervalIntegrable (fun v : ℝ => 2 * ‖errTw χ (x - h) - errTw χ (x - v)‖ ^ 2)
      MeasureTheory.volume (2 * h) (3 * h) := (sv_average_aux1 χ _ _ _ _).const_mul 2
  rw [h1, h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i1 i2]
  exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (i1.add i2)
    (fun v _ => sv_average_aux0 _ _ _)

theorem sv_average {q : ℕ} (χ : DirichletCharacter ℂ q) (h Y : ℕ) (hh : 1 ≤ h) (hY : 2 * h ≤ Y) :
    (h : ℝ) * (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      2 * ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
        ∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 := by
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hI0 : ∀ (m : ℕ) (a b : ℝ), a ≤ b →
      0 ≤ ∫ v in a..b, ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
    fun m a b hab => intervalIntegral.integral_nonneg hab (fun v _ => by positivity)
  have h1 : (∑ m ∈ Finset.Ioc Y (2 * Y), ∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) ≤
      ∑ m ∈ Finset.Ioc (Y - h) (2 * Y), ∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.sub_le _ _))
      (fun m _ _ => hI0 m _ _ (by linarith))
  have h2 : (∑ m ∈ Finset.Ioc Y (2 * Y), ∫ v in (h : ℝ)..(2 * (h : ℝ)),
        ‖errTw χ ((m - h : ℕ) : ℝ) - errTw χ (((m - h : ℕ) : ℝ) - v)‖ ^ 2) ≤
      ∑ m ∈ Finset.Ioc (Y - h) (2 * Y), ∫ v in (h : ℝ)..(2 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 := by
    have inj : Set.InjOn (fun m : ℕ => m - h) (Finset.Ioc Y (2 * Y) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Finset.mem_Ioc.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hb)
      have hab' : a - h = b - h := hab
      omega
    rw [← Finset.sum_image (f := fun m : ℕ => ∫ v in (h : ℝ)..(2 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hI0 m _ _ (by linarith))
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_Ioc] at hm ⊢
    omega
  have h3 : ∀ m ∈ Finset.Ioc Y (2 * Y),
      (h : ℝ) * ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2 ≤
        2 * (∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)),
          ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) +
        2 * (∫ v in (h : ℝ)..(2 * (h : ℝ)),
          ‖errTw χ ((m - h : ℕ) : ℝ) - errTw χ (((m - h : ℕ) : ℝ) - v)‖ ^ 2) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Nat.cast_sub (by omega : h ≤ m)]
    exact sv_average_aux2 χ (h : ℝ) (m : ℝ) hh0
  have h4 : ∀ m ∈ Finset.Ioc (Y - h) (2 * Y),
      (∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) =
      (∫ v in (h : ℝ)..(2 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) +
        ∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
    fun m _ => (intervalIntegral.integral_add_adjacent_intervals (sv_average_aux1 χ _ _ _ _)
      (sv_average_aux1 χ _ _ _ _)).symm
  rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib]
  have h5 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h5
  linarith

theorem sv_theta {q : ℕ} (χ : DirichletCharacter ℂ q) (h Y : ℕ) (hh : 1 ≤ h) (hY : 2 * h ≤ Y) :
    (∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
        ∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) ≤
      2 * (Y : ℝ) * ∫ θ in (h : ℝ) / (2 * (Y : ℝ))..(3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)),
        ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
          ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hYR : 2 * (h : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hint : ∀ m : ℕ, IntervalIntegrable
      (fun θ : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) MeasureTheory.volume
      ((h : ℝ) / (2 * (Y : ℝ))) ((3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ))) := by
    intro m
    have e := errTw_sq_intervalIntegrable χ (errTw χ (m : ℝ)) (m : ℝ) (-(m : ℝ))
      ((h : ℝ) / (2 * (Y : ℝ))) ((3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)))
    have e2 : ∀ θ : ℝ, (m : ℝ) + -(m : ℝ) * θ = (1 - θ) * (m : ℝ) := fun θ => by ring
    simp only [e2] at e
    exact e
  rw [intervalIntegral.integral_finsetSum (fun m _ => hint m), Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  rw [Finset.mem_Ioc] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have hm1R : (Y : ℝ) - (h : ℝ) < (m : ℝ) := by
    have h1 : Y < m + h := by omega
    have h2 : (Y : ℝ) < (m : ℝ) + (h : ℝ) := by exact_mod_cast h1
    linarith
  have hm2R : (m : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hm2
  have hYh : (0 : ℝ) < (Y : ℝ) - (h : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := by linarith
  have hA : (h : ℝ) / (2 * (Y : ℝ)) ≤ (h : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_left hh0 hmpos hm2R
  have hB : (h : ℝ) / (m : ℝ) ≤ (3 * (h : ℝ)) / (m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hmpos.le
  have hC : (3 * (h : ℝ)) / (m : ℝ) ≤ (3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)) :=
    div_le_div_of_nonneg_left (by linarith) hYh hm1R.le
  have key : (∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) =
      (m : ℝ) * ∫ θ in (h : ℝ) / (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 := by
    have e : (m : ℝ) • (∫ θ in (h : ℝ) / (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - θ * (m : ℝ))‖ ^ 2) =
        ∫ v in (h : ℝ) / (m : ℝ) * (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ) * (m : ℝ),
          ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
      intervalIntegral.smul_integral_comp_mul_right
        (fun v : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) (m : ℝ)
    have e2 : ∀ θ : ℝ, (m : ℝ) - θ * (m : ℝ) = (1 - θ) * (m : ℝ) := fun θ => by ring
    rw [div_mul_cancel₀ _ hmpos.ne', div_mul_cancel₀ _ hmpos.ne', smul_eq_mul] at e
    simp only [e2] at e
    exact e.symm
  have hle : (∫ θ in (h : ℝ) / (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤
      ∫ θ in (h : ℝ) / (2 * (Y : ℝ))..(3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hA hB hC
      (Filter.Eventually.of_forall (fun θ => by positivity)) (hint m)
  have hnn : 0 ≤ ∫ θ in (h : ℝ) / (2 * (Y : ℝ))..(3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (hA.trans (hB.trans hC)) (fun θ => by positivity)
  rw [key]
  exact (mul_le_mul_of_nonneg_left hle hmpos.le).trans (mul_le_mul_of_nonneg_right hm2R hnn)

theorem ms_interior :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (h Y : ℕ),
      2 ≤ n → q ≤ n → 1 ≤ h → 8 * h ≤ Y → Y ≤ n →
      (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
        C * (Y : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hmw⟩ := mult_window_discrete
  refine ⟨1000 * C, by positivity, ?_⟩
  intro n q _ χ h Y hn hq hh hY hYn
  have h1 := sv_average χ h Y hh (by omega)
  have h2 := sv_theta χ h Y hh (by omega)
  have hk : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hy : 8 * (h : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hyn : (Y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hYn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy0 : (0 : ℝ) < (Y : ℝ) := by linarith
  have hyk : (0 : ℝ) < (Y : ℝ) - (h : ℝ) := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  have hL2 : 1 / 2 < L := by
    have h3 := Real.log_two_gt_d9
    have h4 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    rw [hL]; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (h : ℝ) / (2 * (Y : ℝ)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)) := ⟨_, rfl⟩
  rw [← ha, ← hb] at h2
  rw [← hL]
  have ha0 : 0 < a := by rw [ha]; exact div_pos (by linarith) (by linarith)
  have hkk : 8 * (h : ℝ) * (h : ℝ) ≤ (Y : ℝ) * (h : ℝ) :=
    mul_le_mul_of_nonneg_right hy (by linarith)
  have hab : a ≤ b := by
    rw [ha, hb, div_le_div_iff₀ (by linarith) hyk]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < (h : ℝ)) hy0, sq_nonneg (h : ℝ)]
  have hb2 : b ≤ 3 / 7 := by
    rw [hb, div_le_div_iff₀ hyk (by norm_num)]
    linarith
  have ha1 : 1 / (4 * (n : ℝ)) ≤ a := by
    rw [ha, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hk (by linarith : (0 : ℝ) ≤ (n : ℝ))]
  have hw : (Y : ℝ) * b ≤ 24 * (h : ℝ) / 7 := by
    rw [hb, mul_div_assoc', div_le_div_iff₀ hyk (by norm_num)]
    nlinarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hw0 : 0 ≤ (Y : ℝ) * b := mul_nonneg hy0.le hb0.le
  have hIco : Finset.Ioc (Y - h) (2 * Y) = Finset.Ico (Y - h + 1) (2 * Y + 1) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * ((3 * (Y : ℝ)) ^ 2 * b * L ^ 4 +
      ((Y : ℝ) + (h : ℝ)) * L ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg hC.le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hb0.le)
      (by positivity)) (mul_nonneg (by positivity) (sq_nonneg _)))
  have hFle : ∀ θ ∈ Set.Icc a b, (∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤ K := by
    intro θ hθ
    have h3 := hmw n q χ (Y - h + 1) (2 * Y + 1) θ hn hq (by omega) (by omega) (by omega)
      (ha1.trans hθ.1) (by linarith [hθ.2])
    rw [← hIco, ← hL] at h3
    refine h3.trans ?_
    rw [hK]
    apply mul_le_mul_of_nonneg_left _ hC.le
    push_cast [Nat.cast_sub (show h ≤ Y by omega)]
    have hθ0 : 0 ≤ θ := ha0.le.trans hθ.1
    have h4 : (2 * (Y : ℝ) + 1) ^ 2 ≤ (3 * (Y : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : (2 * (Y : ℝ) + 1) ^ 2 * θ * L ^ 4 ≤ (3 * (Y : ℝ)) ^ 2 * b * L ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul h4 hθ.2 hθ0 (by positivity)) (by positivity)
    linarith
  have hFint : IntervalIntegrable (fun θ : ℝ => ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) MeasureTheory.volume a b := by
    have h3 : ∀ m ∈ Finset.Ioc (Y - h) (2 * Y), IntervalIntegrable (fun θ : ℝ =>
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) MeasureTheory.volume a b := by
      intro m _
      have h4 := errTw_sq_intervalIntegrable χ (errTw χ (m : ℝ)) (m : ℝ) (-(m : ℝ)) a b
      have h5 : (fun θ : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) =
          (fun v : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) + -(m : ℝ) * v)‖ ^ 2) := by
        funext θ
        rw [show (1 - θ) * (m : ℝ) = (m : ℝ) + -(m : ℝ) * θ by ring]
      rw [h5]; exact h4
    have h6 := IntervalIntegrable.sum (Finset.Ioc (Y - h) (2 * Y)) h3
    convert h6 using 1
    funext θ
    rw [Finset.sum_apply]
  have h6 : (∫ θ in a..b, ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤ (b - a) * K := by
    have h8 := intervalIntegral.integral_mono_on hab hFint (intervalIntegrable_const (c := K)) hFle
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h8
  have h7 : (b - a) * K ≤ b * K := mul_le_mul_of_nonneg_right (by linarith) hK0
  have e1 : (Y : ℝ) * (b * K) = C * (9 * (Y : ℝ) * ((Y : ℝ) * b) ^ 2 * L ^ 4 +
      ((Y : ℝ) * b) * ((Y : ℝ) + (h : ℝ)) * L ^ 2) := by
    rw [hK]; ring
  have hL4 : L ^ 2 ≤ 4 * L ^ 4 := by
    have h8 : 1 / 4 ≤ L ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg L) (by linarith : (0 : ℝ) ≤ 4 * L ^ 2 - 1)]
  have e2 : 9 * (Y : ℝ) * ((Y : ℝ) * b) ^ 2 * L ^ 4 ≤
      9 * (Y : ℝ) * (24 * (h : ℝ) / 7) ^ 2 * L ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw 2)
      (by positivity)) (by positivity)
  have e3 : ((Y : ℝ) * b) * ((Y : ℝ) + (h : ℝ)) * L ^ 2 ≤
      (24 * (h : ℝ) / 7) * (9 / 8 * (Y : ℝ)) * L ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hw (by linarith) (by positivity) (by positivity))
      (sq_nonneg L)
  have e4 : (h : ℝ) * (Y : ℝ) * L ^ 2 ≤ (h : ℝ) ^ 2 * (Y : ℝ) * (4 * L ^ 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hy0.le) hL4 (sq_nonneg L)
      (by positivity)
  have e0 : (0 : ℝ) ≤ (Y : ℝ) * (h : ℝ) ^ 2 * L ^ 4 := by positivity
  have e5 : (Y : ℝ) * (b * K) ≤ C * (122 * (Y : ℝ) * (h : ℝ) ^ 2 * L ^ 4) := by
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith
  have e6 : 0 ≤ C * ((Y : ℝ) * (h : ℝ) ^ 2 * L ^ 4) := mul_nonneg hC.le e0
  have e7 := mul_le_mul_of_nonneg_left (h6.trans h7) hy0.le
  have hfin : (h : ℝ) * (∑ m ∈ Finset.Ioc Y (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      (h : ℝ) * (1000 * C * (Y : ℝ) * (h : ℝ) * L ^ 4) := by
    linarith
  exact le_of_mul_le_mul_left hfin (by linarith)

theorem dyadic_sum_le (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m) (K : ℝ) (hK : 0 ≤ K) (Y0 n : ℕ)
    (hY0 : 1 ≤ Y0)
    (hblock : ∀ Y : ℕ, Y0 ≤ Y → Y ≤ n → (∑ m ∈ Finset.Ioc Y (2 * Y), c m) ≤ K * (Y : ℝ)) :
    (∑ m ∈ Finset.Ioc Y0 n, c m) ≤ 3 * K * (n : ℝ) := by
  have key : ∀ N : ℕ, N ≤ n → (∑ m ∈ Finset.Ioc Y0 N, c m) ≤ 3 * K * (N : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      rcases Nat.lt_or_ge Y0 N with h | h
      · obtain ⟨Y, hY1, hY2, hY3⟩ : ∃ Y, Y < N ∧ N ≤ 2 * Y ∧ 2 * Y ≤ N + 1 :=
          ⟨(N + 1) / 2, by omega, by omega, by omega⟩
        rcases Nat.lt_or_ge Y Y0 with h2 | h2
        · have h3 : (∑ m ∈ Finset.Ioc Y0 N, c m) ≤ ∑ m ∈ Finset.Ioc Y0 (2 * Y0), c m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega))
              (fun m _ _ => hc m)
          have h4 := hblock Y0 le_rfl (by omega)
          have h5 : (Y0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.le
          have h6 : K * (Y0 : ℝ) ≤ K * (N : ℝ) := mul_le_mul_of_nonneg_left h5 hK
          have h7 : 0 ≤ K * (N : ℝ) := mul_nonneg hK (Nat.cast_nonneg N)
          linarith
        · have h3 := Finset.sum_Ioc_consecutive c h2 hY1.le
          have h4 : (∑ m ∈ Finset.Ioc Y N, c m) ≤ ∑ m ∈ Finset.Ioc Y (2 * Y), c m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hY2)
              (fun m _ _ => hc m)
          have h5 := hblock Y h2 (by omega)
          have h6 := ih Y hY1 (by omega)
          have h7 : (4 : ℝ) * (Y : ℝ) ≤ 3 * (N : ℝ) := by
            have h8 : 4 * Y ≤ 3 * N := by omega
            exact_mod_cast h8
          have h9 : K * ((4 : ℝ) * (Y : ℝ)) ≤ K * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left h7 hK
          linarith
      · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (by norm_num) hK) (Nat.cast_nonneg N)
  exact key n le_rfl

theorem ms_vonMangoldt_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) (m h n : ℕ) (hmh : h ≤ m)
    (hmn : m ≤ n) :
    winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n)) =
      errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ)) := by
  rw [min_eq_left hmn, show (m : ℝ) - (h : ℝ) = ((m - h : ℕ) : ℝ) by rw [Nat.cast_sub hmh],
    show m + 1 - h = m - h + 1 by omega]
  unfold winErr errTw
  rw [Nat.floor_natCast, Nat.floor_natCast, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sub _ (by omega : m - h + 1 ≤ m + 1), Nat.card_Ico,
    show m + 1 - (m - h + 1) = h by omega]
  have e4 : ∀ k : ℕ, GoldbachSmoothing.twistedCoefficient χ k =
      (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) := fun k => mul_comm _ _
  simp only [e4]
  by_cases hχ : χ = 1
  · have hfl : Goldbach.principalFlag χ = 1 := by simp [Goldbach.principalFlag, hχ]
    rw [ite_eq_left hχ, hfl]
    push_cast [Nat.cast_sub hmh]
    ring
  · have hfl : Goldbach.principalFlag χ = 0 := by simp [Goldbach.principalFlag, hχ]
    rw [ite_eq_right hχ, hfl]
    ring

theorem ms_vonMangoldt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ n → q ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ Finset.range (n + 1 + h),
        ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
        C * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C1, hC1, hb1⟩ := GoldbachGRHCharacter.twistedMangoldtInterval grh
  obtain ⟨C2, hC2, hb2⟩ := ms_interior
  refine ⟨810 * C1 ^ 2 + 3 * C2, by positivity, ?_⟩
  intro n q h _ χ hn hq hh hhn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqn : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hL0 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) := by
    apply Real.log_nonneg
    nlinarith
  have hlog : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
    have h1 : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 3) := by
      apply Real.log_le_log (by positivity)
      calc 2 * (q : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have hpt : ∀ m : ℕ, ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
      (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2 ≤ 81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4 := by
    intro m
    have h1 : ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ≤
        C1 * Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) ^ 2 := by
      by_cases hab : m + 1 - h ≤ min m n
      · refine (hb1 q χ n (m + 1 - h) (min m n) hn hab (min_le_right _ _)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 2)
          (mul_nonneg hC1.le (Real.sqrt_nonneg _))
      · have h0 : winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n)) = 0 := by
          rw [Finset.Icc_eq_empty hab]
          simp [winErr]
        rw [h0, norm_zero]
        positivity
    calc ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2
        ≤ (C1 * Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 81 * C1 ^ 2 * Real.sqrt (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 4 := by ring
      _ = 81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdy : (∑ m ∈ Finset.Ioc (8 * h) n,
      ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (n : ℝ) ^ 4) * n := by
    apply dyadic_sum_le (fun m : ℕ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
      (fun m => by positivity) (C2 * h * Real.log (n : ℝ) ^ 4) (by positivity) (8 * h) n
      (by omega)
    intro Y hY hYn
    calc (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
        ≤ C2 * (Y : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := hb2 n q χ h Y hn hq hh hY hYn
      _ = C2 * h * Real.log (n : ℝ) ^ 4 * Y := by ring
  have hA : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (n : ℝ) ^ 4) * n := by
    have hs : (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n) =
        Finset.Ioc (8 * h) n := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [hs]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) hdy
    rw [ms_vonMangoldt_aux1 χ m h n (by have := (Finset.mem_Ioc.mp hm).1; omega)
      (Finset.mem_Ioc.mp hm).2]
  have hB : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      10 * h * (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := by
    have hcard : ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card ≤
        10 * h := by
      have hsub : (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)) ⊆
          Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hm ⊢
        omega
      calc ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card
          ≤ (Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range (8 * h + 1)).card + (Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_union_le _ _
        _ ≤ 10 * h := by rw [Finset.card_range, Nat.card_Ico]; omega
    calc (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
          ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2)
        ≤ ∑ _m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
            81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4 := Finset.sum_le_sum fun m _ => hpt m
      _ = (((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card : ℝ) *
            (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 10 * h * (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1 + h))
    (fun m => 8 * h < m ∧ m ≤ n)]
  calc _ ≤ 3 * (C2 * h * Real.log (n : ℝ) ^ 4) * n +
        10 * h * (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := add_le_add hA hB
    _ = (810 * C1 ^ 2 + 3 * C2) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by ring

end SqrtBandGRH

end RoughShiftExceptionalLibrary
