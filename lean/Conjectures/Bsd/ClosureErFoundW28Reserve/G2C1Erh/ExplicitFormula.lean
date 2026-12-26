import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.ExplicitFormula_6

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real ArithmeticFunction

namespace G2C1Beal55Split

section ChebyshevPsi

/-- Main explicit-formula Chebyshev `ψ_K(X)` estimate, uniform in `K` and `X ≥ 2`,
with linear dependence on `log |discr K|`. -/
theorem chebyshev_psi_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] (X : ℕ), 2 ≤ X →
      |∑ m ∈ Finset.range (X + 1), idealVonMangoldt K m - (X : ℝ)| ≤
        C * Real.sqrt X * Real.log X *
          ((Module.finrank ℚ K : ℝ) * Real.log X + Real.log |(NumberField.discr K : ℝ)|) := by
  obtain ⟨C_L, hCL, hL_bd⟩ := left_vertical_integral_linear_bound
  obtain ⟨C_Z, hCZ, hZ_bd⟩ := zero_sum_linear_bound
  let C : ℝ := C_L + C_Z + 10
  refine ⟨C, by positivity, fun K _ _ X hX => ?_⟩
  have _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  let x : ℝ := (X : ℝ)
  have hx2 : 2 ≤ x := by show (2 : ℝ) ≤ (X : ℝ); exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  let h : ℝ := Real.sqrt x
  have hh0 : 0 < h := Real.sqrt_pos.mpr hx0
  let n : ℝ := Module.finrank ℚ K
  let D : ℝ := |(NumberField.discr K : ℝ)|
  let logD : ℝ := Real.log D
  have hn1 : 1 ≤ n := by
    show (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hD1 : 1 ≤ D := by
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hlogD_nn : 0 ≤ logD := Real.log_nonneg hD1
  have hlog2_le : (1 / 2 : ℝ) ≤ Real.log x := by
    have he : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le hx0).mpr (he.trans hx2)
  -- Step 1: Smoothed Mellin inversion on `Re(s) = 2`.
  let a : ℕ → ℂ := fun m => (idealVonMangoldt K m : ℂ)
  have ha0 : a 0 = 0 := by simp [a, idealVonMangoldt_zero]
  have hAbs : Summable fun m => ‖LSeries.term a (2 : ℂ) m‖ :=
    (LSeriesSummable_idealVonMangoldt K (s := (2 : ℂ)) (by simp)).norm
  have hmellin := G2C1Smoothing.cutoff_tsum_eq_vertical a ha0 hx0 hh0 (by norm_num : (0 : ℝ) < 2) hAbs
  simp only [Complex.ofReal_ofNat] at hmellin
  let f : ℂ → ℂ := fun z => (-logDeriv g z + 1 / (z - 1)) * G2C1Smoothing.kernel x h z
  have hf_eq_right : (fun t : ℝ => LSeries a ((2 : ℂ) + (t : ℂ) * Complex.I) *
      G2C1Smoothing.kernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => f ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    dsimp only [f, a]
    rw [LSeries_idealVonMangoldt_eq K hg (by simp)]
  have hf_int : Integrable (fun t : ℝ => f ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← hf_eq_right]
    have h2c : (((2 : ℝ) : ℂ)) = (2 : ℂ) := by norm_num
    simpa only [h2c] using
      G2C1Smoothing.integrable_LSeries_mul_kernel a hx0 hh0 (by norm_num : (0 : ℝ) < 2) hAbs
  -- Step 2: Good height sequences for horizontal contours.
  let P : ℝ → Prop := fun u =>
    (∀ z : ℂ, 0 < z.re → z.re < 1 → g z = 0 → z.im ≠ u) ∧
    ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
      ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
          1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤
        500000 * fieldWeight K u ^ 2
  obtain ⟨lower, upper, _, hSign, hP, hLowerBot, hUpperTop, hLowerAbs, hUpperAbs⟩ :=
    G2C1Contour.exists_height_sequences P (fun T hT => exists_good_height_horizontal K hg T hT)
  -- Step 3: Rectangular residue identity for each `k : ℕ`.
  let Rbox (k : ℕ) : Set ℂ := Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lower k) (upper k)
  have hS_exists (k : ℕ) : ∃ S : Finset ℂ,
      (∀ z ∈ Rbox k, g z = 0 ↔ z ∈ S) ∧
      (∀ ρ ∈ S, (9 / 20 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ lower k < ρ.im ∧ ρ.im < upper k) ∧
      (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ g ρ = 0) := by
    have hfin : {z ∈ Rbox k | g z = 0}.Finite := by
      let J : Finset ℤ := Finset.Icc (⌊lower k⌋ - 1) (⌈upper k⌉ + 1)
      have hcov : {z ∈ Rbox k | g z = 0} ⊆ ⋃ j ∈ (J : Set ℤ),
          {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (j : ℝ)| ≤ 1 / 2 ∧ g z = 0} := by
        intro z ⟨hzbox, hgz⟩
        have hzre := (Complex.mem_reProdIm.mp hzbox).1
        have hzim := (Complex.mem_reProdIm.mp hzbox).2
        have hhalf : z.re = 1 / 2 := continuation_zeros_on_half K hg (by linarith [hzre.1]) hgz
        let j : ℤ := ⌊z.im + 1 / 2⌋
        refine Set.mem_biUnion (x := j) ?_ ⟨by linarith, by linarith, ?_, hgz⟩
        · rw [Finset.mem_coe, Finset.mem_Icc]
          have h1 : (⌊lower k⌋ : ℝ) - 1 ≤ (j : ℝ) := by
            have := Int.floor_le (lower k)
            have := Int.lt_floor_add_one (z.im + 1 / 2)
            linarith [hzim.1]
          have h2 : (j : ℝ) ≤ (⌈upper k⌉ : ℝ) + 1 := by
            have := Int.le_ceil (upper k)
            have := Int.floor_le (z.im + 1 / 2)
            linarith [hzim.2]
          constructor
          · exact_mod_cast (show ((⌊lower k⌋ - 1 : ℤ) : ℝ) ≤ (j : ℝ) by push_cast; linarith)
          · exact_mod_cast (show (j : ℝ) ≤ ((⌈upper k⌉ + 1 : ℤ) : ℝ) by push_cast; linarith)
        · rw [abs_le]
          have h1 := Int.floor_le (z.im + 1 / 2)
          have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
          constructor <;> linarith
      exact (J.finite_toSet.biUnion fun j _ => (strip_band_zero_count K hg (j : ℝ)).1).subset hcov
    refine ⟨hfin.toFinset, fun z hz => by simp [hz], ?_, ?_⟩
    · intro ρ hρ
      have hρm := (hfin.mem_toFinset.mp hρ)
      have hρbox := Complex.mem_reProdIm.mp hρm.1
      have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg (by linarith [hρbox.1.1]) hρm.2
      have hne_l : ρ.im ≠ lower k := (hP k).1.1 ρ (by linarith) (by linarith) hρm.2
      have hne_u : ρ.im ≠ upper k := (hP k).2.1 ρ (by linarith) (by linarith) hρm.2
      exact ⟨by linarith, by linarith,
        lt_of_le_of_ne hρbox.2.1 (Ne.symm hne_l), lt_of_le_of_ne hρbox.2.2 hne_u⟩
    · intro ρ hρ
      have hρm := (hfin.mem_toFinset.mp hρ)
      have hρbox := Complex.mem_reProdIm.mp hρm.1
      have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg (by linarith [hρbox.1.1]) hρm.2
      exact ⟨by linarith, by linarith, hρm.2⟩
  choose S hS_iff hS_int hS_strip using hS_exists
  let L_seq : ℕ → ℂ := fun k =>
    ∫ y : ℝ in lower k..upper k, f (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let Z_seq : ℕ → ℂ := fun k =>
    ∑ ρ ∈ S k, (analyticOrderNatAt g ρ : ℂ) * G2C1Smoothing.kernel x h ρ
  let H_seq : ℕ → ℂ := fun k =>
    Complex.I * ((∫ σ : ℝ in (9 / 20 : ℝ)..2, f ((σ : ℂ) + (lower k : ℂ) * Complex.I)) -
      ∫ σ : ℝ in (9 / 20 : ℝ)..2, f ((σ : ℂ) + (upper k : ℂ) * Complex.I))
  have hrect : ∀ k : ℕ,
      (∫ y : ℝ in lower k..upper k, f ((2 : ℂ) + (y : ℂ) * Complex.I)) =
        L_seq k + (2 * Real.pi) • (G2C1Smoothing.kernel x h 1 - Z_seq k) + H_seq k := by
    intro k
    have hK_ana : AnalyticOnNhd ℂ (G2C1Smoothing.kernel x h) (Rbox k) := fun z hz =>
      G2C1Smoothing.kernel_analytic hx0 hh0 z (by
        show 0 < z.re
        linarith [(Complex.mem_reProdIm.mp hz).1.1])
    have hord (ρ : ℂ) (_ : ρ ∈ S k) : analyticOrderAt g ρ ≠ ⊤ :=
      (show AnalyticOnNhd ℂ g Set.univ from fun w _ => hg.entire.analyticAt w).analyticOrderAt_ne_top_of_isPreconnected
        isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ ρ)
        (by rw [(hg.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.one_ne_zero]; exact ENat.zero_ne_top)
    have hres := G2C1Contour.rectBoundaryIntegral_neg_logDeriv_add_pole_mul (a := 9 / 20) (b := 2)
      (c := lower k) (d := upper k) g (G2C1Smoothing.kernel x h) (S k) 1
      (by norm_num) (by norm_num) (hSign k).1 (hSign k).2
      (fun z _ => hg.entire.analyticAt z) hK_ana (hS_iff k) (hS_int k) hord hg.one_ne_zero
    have hright := G2C1Contour.right_vertical_integral_of_rect hres
    simpa only [f, L_seq, Z_seq, H_seq, one_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using hright
  -- Step 4: Horizontal integrals vanish as `k → ∞`.
  have hH_zero : Tendsto H_seq atTop (𝓝 0) := by
    let A_h : ℝ := 500000 * (3 * n + 1) ^ 2
    have hfw_log (u : ℝ) : fieldWeight K u ≤ (3 * n + 1) * Real.log (2 * D * (2 + |u|)) := by
      unfold fieldWeight
      have h8 : 8 + |u| ≤ (2 * (2 + |u|)) ^ 2 := by nlinarith [abs_nonneg u]
      have h2D : 2 * (2 + |u|) ≤ 2 * D * (2 + |u|) := by nlinarith [abs_nonneg u]
      have hlog1 : Real.log (8 + |u|) ≤ 2 * Real.log (2 * D * (2 + |u|)) := by
        calc
          Real.log (8 + |u|) ≤ Real.log ((2 * (2 + |u|)) ^ 2) := Real.log_le_log (by positivity) h8
          _ = 2 * Real.log (2 * (2 + |u|)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.log (2 * D * (2 + |u|)) := by gcongr
      have hlog2 : logD ≤ Real.log (2 * D * (2 + |u|)) :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg u])
      have hlog_nn : 0 ≤ Real.log (2 * D * (2 + |u|)) := Real.log_nonneg (by nlinarith [abs_nonneg u])
      dsimp only [n, D, logD]
      nlinarith
    have hbound_h (u : ℝ) (hu : P u) : ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
            1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤
          A_h * Real.log (2 * D * (2 + |u|)) ^ 2 := by
      intro σ hσ
      calc
        ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
            1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖
          ≤ 500000 * fieldWeight K u ^ 2 := hu.2 σ hσ
        _ ≤ 500000 * ((3 * n + 1) * Real.log (2 * D * (2 + |u|))) ^ 2 := by
            gcongr; exact fieldWeight_nonneg K u; exact hfw_log u
        _ = A_h * Real.log (2 * D * (2 + |u|)) ^ 2 := by dsimp only [A_h]; ring
    have hbot := G2C1Contour.tendsto_horizontal_kernel_integral_zero (a := 9 / 20) (q := D) (A := A_h)
      hx2 hh0 (by norm_num) hD1 (by positivity) (fun z => -logDeriv g z + 1 / (z - 1))
      lower hLowerAbs (Filter.Eventually.of_forall fun k => hbound_h (lower k) (hP k).1)
    have htop := G2C1Contour.tendsto_horizontal_kernel_integral_zero (a := 9 / 20) (q := D) (A := A_h)
      hx2 hh0 (by norm_num) hD1 (by positivity) (fun z => -logDeriv g z + 1 / (z - 1))
      upper hUpperAbs (Filter.Eventually.of_forall fun k => hbound_h (upper k) (hP k).2)
    simpa only [H_seq, f, sub_self, mul_zero] using (hbot.sub htop).const_mul Complex.I
  -- Step 5: Combine contour bounds via `vertical_contour_error_le` and remove smoothing.
  have hcontour := G2C1Contour.vertical_contour_error_le hf_int hLowerBot hUpperTop hH_zero
    (Filter.Eventually.of_forall hrect)
    (Lbound := C_L * h * (n + logD))
    (Filter.Eventually.of_forall fun k => hL_bd K hg x (lower k) (upper k) hx2 (le_trans (hSign k).1.le (hSign k).2.le))
    (Zbound := C_Z * h * Real.log x * (n * Real.log x + logD))
    (Filter.Eventually.of_forall fun k => hZ_bd K hg x (S k) hx2 (hS_strip k))
  rw [← hf_eq_right, ← hmellin, G2C1Smoothing.kernel_at_one hh0] at hcontour
  have hsmooth := G2C1Smoothing.norm_cutoff_sub_sharp a X hh0 (M := n * Real.log (2 * x)) (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); positivity) (fun m hm => by
      dsimp only [a]
      rw [Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldt_nonneg K m)]
      by_cases hm0 : m = 0
      · subst hm0; rw [idealVonMangoldt_zero]
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); positivity
      · calc
          idealVonMangoldt K m ≤ n * Λ m := idealVonMangoldt_le_finrank_mul_vonMangoldt K m
          _ ≤ n * Real.log (m : ℝ) := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by positivity)
          _ ≤ n * Real.log (2 * x) := by
              have hsq_le : h ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by linarith)) (by positivity))
  have hsharp_diff : ‖(∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ)‖ ≤
      ‖(∑' m, a m * G2C1Smoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)‖ +
        ‖(∑' m, a m * G2C1Smoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m‖ + h / 2 := by
    have heq : (∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ) =
        ((∑' m, a m * G2C1Smoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)) -
          ((∑' m, a m * G2C1Smoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m) +
          ((h / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    calc
      ‖((∑' m, a m * G2C1Smoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)) -
          ((∑' m, a m * G2C1Smoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m) +
          ((h / 2 : ℝ) : ℂ)‖
        ≤ ‖((∑' m, a m * G2C1Smoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)) -
            ((∑' m, a m * G2C1Smoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m)‖ +
          ‖((h / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(∑' m, a m * G2C1Smoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)‖ +
          ‖(∑' m, a m * G2C1Smoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m‖ + h / 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [norm_sub_le ((∑' m, a m * G2C1Smoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ))
            ((∑' m, a m * G2C1Smoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m)]
  have hcast_lhs : |∑ m ∈ Finset.range (X + 1), idealVonMangoldt K m - x| =
      ‖(∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ)‖ := by
    have heq : (∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ) =
        (((∑ m ∈ Finset.range (X + 1), idealVonMangoldt K m - x : ℝ)) : ℂ) := by
      simp [a]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num) hx2]
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hL_term : (1 / (2 * Real.pi)) * (C_L * h * (n + logD)) ≤
      C_L * h * Real.log x * (n * Real.log x + logD) := by
    have hdiv : (1 / (2 * Real.pi)) * (C_L * h * (n + logD)) ≤ C_L * h * ((n + logD) / 4) := by
      have h4pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [show (1 / (2 * Real.pi)) * (C_L * h * (n + logD)) = C_L * h * ((n + logD) / (2 * Real.pi)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (by norm_num) h4pi) (by positivity)
    have hlog_sq : (1 / 4 : ℝ) ≤ Real.log x * Real.log x := by nlinarith [hlog2_le]
    have hinner : (n + logD) / 4 ≤ Real.log x * (n * Real.log x + logD) := by
      have hn_part : n / 4 ≤ n * (Real.log x * Real.log x) := by nlinarith [hlog_sq, hn1]
      have hD_part : logD / 4 ≤ Real.log x * logD := by nlinarith [hlog2_le, hlogD_nn]
      linarith
    calc
      (1 / (2 * Real.pi)) * (C_L * h * (n + logD))
        ≤ C_L * h * ((n + logD) / 4) := hdiv
      _ ≤ C_L * h * (Real.log x * (n * Real.log x + logD)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C_L * h * Real.log x * (n * Real.log x + logD) := by ring
  rw [hcast_lhs]
  calc
    ‖(∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ)‖
      ≤ ((1 / (2 * Real.pi)) * (C_L * h * (n + logD)) +
          C_Z * h * Real.log x * (n * Real.log x + logD)) + h * (n * Real.log (2 * x)) + h / 2 := by
        linarith [hsharp_diff, hcontour, hsmooth]
    _ ≤ C_L * h * Real.log x * (n * Real.log x + logD) +
        C_Z * h * Real.log x * (n * Real.log x + logD) +
        h * (n * (2 * Real.log x)) + h / 2 := by
        have h1 : h * (n * Real.log (2 * x)) ≤ h * (n * (2 * Real.log x)) := by gcongr
        linarith [hL_term, h1]
    _ ≤ C * Real.sqrt X * Real.log X *
        ((Module.finrank ℚ K : ℝ) * Real.log X + Real.log |(NumberField.discr K : ℝ)|) := by
        have hinner : C_L * Real.log x * (n * Real.log x + logD) +
            C_Z * Real.log x * (n * Real.log x + logD) + n * (2 * Real.log x) + 1 / 2 ≤
            C * Real.log x * (n * Real.log x + logD) := by
          have hlog_sq : Real.log x ≤ 2 * (Real.log x * Real.log x) := by nlinarith [hlog2_le]
          have h14 : (1 / 4 : ℝ) ≤ Real.log x * Real.log x := by nlinarith [hlog2_le]
          have h10 : n * (2 * Real.log x) + 1 / 2 ≤ 10 * Real.log x * (n * Real.log x + logD) := by
            have ha : n * (2 * Real.log x) ≤ 4 * (n * (Real.log x * Real.log x)) := by
              have := mul_le_mul_of_nonneg_left hlog_sq (by linarith : 0 ≤ 2 * n)
              linarith
            have hb : (1 / 2 : ℝ) ≤ 6 * (n * (Real.log x * Real.log x)) := by
              have h1 : (1 / 4 : ℝ) ≤ n * (Real.log x * Real.log x) := by nlinarith [h14, hn1]
              linarith
            have hc : 0 ≤ 10 * Real.log x * logD := by nlinarith [hlog2_le, hlogD_nn]
            linarith
          dsimp only [C]
          linarith
        calc
          C_L * h * Real.log x * (n * Real.log x + logD) +
              C_Z * h * Real.log x * (n * Real.log x + logD) +
              h * (n * (2 * Real.log x)) + h / 2
            = h * (C_L * Real.log x * (n * Real.log x + logD) +
                C_Z * Real.log x * (n * Real.log x + logD) + n * (2 * Real.log x) + 1 / 2) := by ring
          _ ≤ h * (C * Real.log x * (n * Real.log x + logD)) :=
              mul_le_mul_of_nonneg_left hinner hh0.le
          _ = C * Real.sqrt X * Real.log X *
                ((Module.finrank ℚ K : ℝ) * Real.log X + Real.log |(NumberField.discr K : ℝ)|) := by
              dsimp only [h, x, n, D, logD]; ring

end ChebyshevPsi

end G2C1Beal55Split
