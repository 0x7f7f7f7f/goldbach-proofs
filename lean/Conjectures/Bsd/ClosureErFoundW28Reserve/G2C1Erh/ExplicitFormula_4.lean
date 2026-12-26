import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.ExplicitFormula_3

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

section PartialFractionAndBounds
variable (K : Type) [Field K] [NumberField K]

/-- Zero-count bound in any unit-height critical-strip band `|z.im - y| ≤ 1/2`. -/
lemma strip_band_zero_count {g : ℂ → ℂ} (hg : IsContinuation K g) (y : ℝ) :
    let B : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - y| ≤ 1 / 2 ∧ g z = 0}
    B.Finite ∧ (∑ᶠ z : ℂ, B.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) ≤ 50 * fieldWeight K y := by
  intro B
  obtain ⟨Z, hZset, hZcard, _⟩ := disk_partial_fraction_continuation K hg y
  have hsub : B ⊆ (Z : Set ℂ) := by
    intro z hz
    rw [hZset]
    refine ⟨?_, hz.2.2.2⟩
    have hhalf : z.re = 1 / 2 := continuation_zeros_on_half K hg hz.1 hz.2.2.2
    rw [Metric.mem_closedBall, Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hhalf]
    have him2 : (z.im - y) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz.2.2.1 2
    nlinarith
  have hBfin : B.Finite := Z.finite_toSet.subset hsub
  refine ⟨hBfin, ?_⟩
  have hsupp : Function.support (B.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (Z : Set ℂ) :=
    Set.support_indicator_subset.trans hsub
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc
    ∑ z ∈ Z, B.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z
      ≤ ∑ z ∈ Z, (analyticOrderNatAt g z : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : z ∈ B
        · simp [Set.indicator_of_mem hz]
        · simp [Set.indicator_of_notMem hz]
    _ ≤ 50 * fieldWeight K y := hZcard

/-- Existence of good contour heights with quadratic horizontal bound on `Re ∈ [9/20, 2]`. -/
lemma exists_good_height_horizontal {g : ℂ → ℂ} (hg : IsContinuation K g)
    (T : ℝ) (hT : 1 ≤ T ∨ T + 1 ≤ -1) :
    ∃ u ∈ Icc T (T + 1),
      (∀ z : ℂ, 0 < z.re → z.re < 1 → g z = 0 → z.im ≠ u) ∧
      ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
            1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤
          500000 * fieldWeight K u ^ 2 := by
  have hslice1 := strip_band_zero_count K hg T
  have hslice2 := strip_band_zero_count K hg (T + 1)
  let slice : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (T + 1 / 2)| ≤ 1 ∧ g z = 0}
  let B₁ : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - T| ≤ 1 / 2 ∧ g z = 0}
  let B₂ : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (T + 1)| ≤ 1 / 2 ∧ g z = 0}
  have hsub : slice ⊆ B₁ ∪ B₂ := by
    intro z hz
    rcases le_total z.im (T + 1 / 2) with hle | hge
    · left
      refine ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hz.2.2.1).1]
    · right
      refine ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hz.2.2.1).2]
  have hfin : slice.Finite := (hslice1.1.union hslice2.1).subset hsub
  let countBound : ℝ := 50 * fieldWeight K T + 50 * fieldWeight K (T + 1)
  have hcount : (∑ᶠ z : ℂ, slice.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) ≤ countBound := by
    let U := hslice1.1.toFinset ∪ hslice2.1.toFinset
    have hsupp_s : Function.support (slice.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      have hzs := Set.support_indicator_subset hz
      have hzu := hsub hzs
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hzu
    have hsupp1 : Function.support (B₁.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      have h1 := Set.support_indicator_subset hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inl h1
    have hsupp2 : Function.support (B₂.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      have h2 := Set.support_indicator_subset hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inr h2
    rw [finsum_eq_sum_of_support_subset _ hsupp_s]
    have h1eq := finsum_eq_sum_of_support_subset _ hsupp1
    have h2eq := finsum_eq_sum_of_support_subset _ hsupp2
    calc
      ∑ z ∈ U, slice.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z
        ≤ ∑ z ∈ U, (B₁.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z +
            B₂.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hzs : z ∈ slice
          · rw [Set.indicator_of_mem hzs]
            rcases hsub hzs with h1 | h2
            · rw [Set.indicator_of_mem h1]
              exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
            · rw [Set.indicator_of_mem h2]
              exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
          · rw [Set.indicator_of_notMem hzs]
            exact add_nonneg (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
              (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
      _ = (∑ z ∈ U, B₁.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) +
          (∑ z ∈ U, B₂.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := Finset.sum_add_distrib
      _ = (∑ᶠ z, B₁.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) +
          (∑ᶠ z, B₂.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := by rw [← h1eq, ← h2eq]
      _ ≤ countBound := add_le_add hslice1.2 hslice2.2
  have hanchor : g (⟨2, T + 1 / 2⟩ : ℂ) ≠ 0 := continuation_ne_zero_of_one_le_re K hg (by simp)
  obtain ⟨u, huIcc, hgap⟩ := G2C1Contour.exists_goodHeight_of_stripCount T countBound
    (fun z _ => hg.entire.analyticAt z) hanchor hfin hcount
  have hu_ge1 : 1 ≤ |u| := by
    rcases hT with hT1 | hT2
    · have : 1 ≤ u := le_trans hT1 huIcc.1
      rw [abs_of_nonneg (by linarith)]; exact this
    · have : u ≤ -1 := le_trans huIcc.2 hT2
      rw [abs_of_neg (by linarith)]; linarith
  have hfw_comp (y : ℝ) (hy : |y - u| ≤ 1) : fieldWeight K y ≤ 2 * fieldWeight K u := by
    unfold fieldWeight
    have h8 : 8 + |y| ≤ (8 + |u|) ^ 2 := by
      have hyu : |y| ≤ |u| + 1 := by linarith [abs_sub_abs_le_abs_sub y u]
      nlinarith [abs_nonneg u]
    have hlog : Real.log (8 + |y|) ≤ 2 * Real.log (8 + |u|) := by
      calc
        Real.log (8 + |y|) ≤ Real.log ((8 + |u|) ^ 2) := Real.log_le_log (by positivity) h8
        _ = 2 * Real.log (8 + |u|) := by rw [Real.log_pow]; norm_num
    have hlogD_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
      apply Real.log_nonneg
      have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
      exact_mod_cast this
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
  have hcount_le : countBound ≤ 200 * fieldWeight K u := by
    have h1 := hfw_comp T (by rw [abs_le]; constructor <;> linarith [huIcc.1, huIcc.2])
    have h2 := hfw_comp (T + 1) (by rw [abs_le]; constructor <;> linarith [huIcc.1, huIcc.2])
    dsimp only [countBound]
    linarith
  refine ⟨u, huIcc, ?_, ?_⟩
  · intro z hz0 hz1 hgz heq
    have hg1 := hgap z hz0 hz1 hgz
    rw [heq, sub_self, abs_zero] at hg1
    have hpos : (0 : ℝ) < 1 / (2 * (1 + countBound)) := by
      have : 0 ≤ countBound := by dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
      positivity
    linarith
  · intro σ hσ
    obtain ⟨Z, hZset, hZcard, hZpf⟩ := disk_partial_fraction_continuation K hg u
    let s : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = u := by simp [s]
    have hs_mem : s ∈ closedBall (⟨2, u⟩ : ℂ) (249 / 160 : ℝ) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsub : s - (⟨2, u⟩ : ℂ) = ((σ - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hσ.2])]
      linarith [hσ.1]
    have hs_ne : g s ≠ 0 := by
      intro h0
      have hs0 : 0 < s.re := by linarith [hσ.1, hs_re]
      have hhalf : s.re = 1 / 2 := continuation_zeros_on_half K hg hs0 h0
      have hg1 := hgap s hs0 (by linarith) h0
      rw [hs_im, sub_self, abs_zero] at hg1
      have : 0 ≤ countBound := by dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
      linarith [show (0 : ℝ) < 1 / (2 * (1 + countBound)) by positivity]
    have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤
        21000 * fieldWeight K u ^ 2 := by
      calc
        ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖
          ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ Z, (2 * (1 + countBound)) * (analyticOrderNatAt g ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hρmem : ρ ∈ closedBall (⟨2, u⟩ : ℂ) (33 / 20 : ℝ) ∧ g ρ = 0 := by
              have := Set.ext_iff.mp hZset ρ
              exact this.mp (Finset.mem_coe.mpr hρ)
            have hρre_pos : 0 < ρ.re := by
              have hd := Metric.mem_closedBall.mp hρmem.1
              rw [Complex.dist_eq] at hd
              have := Complex.abs_re_le_norm (ρ - (⟨2, u⟩ : ℂ))
              simp at this
              linarith [(abs_le.mp (this.trans hd)).1]
            have hρhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρre_pos hρmem.2
            have hdist : 1 / (2 * (1 + countBound)) ≤ ‖s - ρ‖ := by
              have h1 := hgap ρ hρre_pos (by linarith) hρmem.2
              have h2 := Complex.abs_im_le_norm (s - ρ)
              simp only [Complex.sub_im, hs_im] at h2
              exact h1.trans h2
            have hcb_nn : 0 ≤ countBound := by
              dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
            rw [norm_div, Complex.norm_natCast]
            calc
              (analyticOrderNatAt g ρ : ℝ) / ‖s - ρ‖
                ≤ (analyticOrderNatAt g ρ : ℝ) / (1 / (2 * (1 + countBound))) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdist
              _ = (2 * (1 + countBound)) * (analyticOrderNatAt g ρ : ℝ) := by
                  rw [div_div_eq_mul_div, div_one, mul_comm]
        _ = (2 * (1 + countBound)) * ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (1 + 200 * fieldWeight K u)) * (50 * fieldWeight K u) := by
            have hfw2 := fieldWeight_ge_two K u
            have h1 : 0 ≤ 2 * (1 + countBound) := by
              have : 0 ≤ countBound := by dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
              positivity
            exact mul_le_mul (by linarith) hZcard (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith)
        _ ≤ 21000 * fieldWeight K u ^ 2 := by nlinarith [fieldWeight_ge_two K u]
    have hlog_bd : ‖logDeriv g s‖ ≤ 280000 * fieldWeight K u + 21000 * fieldWeight K u ^ 2 := by
      have htri := norm_sub_le (logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ))
        (-(∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
      linarith [hZpf s hs_mem hs_ne]
    have hpole_bd : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
      have hge1 : 1 ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simp [hs_im] at this
        linarith
      rw [norm_div, norm_one]
      exact (div_le_one (by linarith)).mpr hge1
    calc
      ‖-logDeriv g s + 1 / (s - 1)‖ ≤ ‖logDeriv g s‖ + ‖(1 : ℂ) / (s - 1)‖ := by
        simpa [norm_neg] using norm_add_le (-logDeriv g s) (1 / (s - 1))
      _ ≤ 280000 * fieldWeight K u + 21000 * fieldWeight K u ^ 2 + 1 := by linarith
      _ ≤ 500000 * fieldWeight K u ^ 2 := by nlinarith [fieldWeight_ge_two K u]

end PartialFractionAndBounds

section ContourBounds

variable (K : Type) [Field K] [NumberField K]

/-- Universal integrable majorant on `ℝ` for `(1 + |t|)^(-11/10)`. -/
lemma integrable_one_add_abs_rpow_neg :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(11 / 10 : ℝ))) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 11 / 10) (by norm_num)
  simpa only [Real.norm_eq_abs] using h

/-- Universal integrable majorant on `ℝ` for `log(8 + |t|) * (1 + |t|)^(-11/10)`. -/
lemma integrable_log_mul_rpow_neg :
    Integrable (fun t : ℝ => Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) := by
  have hbase : Integrable (fun t : ℝ => (1 + |t|) ^ (-(21 / 20 : ℝ))) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 21 / 20) (by norm_num)
    simpa only [Real.norm_eq_abs] using h
  have h8ne : ∀ t : ℝ, 8 + |t| ≠ 0 := fun t => ne_of_gt (by linarith [abs_nonneg t])
  have h1ne : ∀ t : ℝ, 1 + |t| ≠ 0 := fun t => ne_of_gt (by linarith [abs_nonneg t])
  have hcont : Continuous (fun t : ℝ => Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) :=
    (Continuous.log (continuous_const.add continuous_abs) h8ne).mul
      ((continuous_const.add continuous_abs).rpow continuous_const fun t => Or.inl (h1ne t))
  refine (hbase.const_mul 40).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hu : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h8u : 8 + |t| ≤ 8 * (1 + |t|) := by linarith [abs_nonneg t]
  have hlog_le : Real.log (8 + |t|) ≤ 40 * (1 + |t|) ^ (1 / 20 : ℝ) := by
    have h1 : Real.log (8 + |t|) ≤ Real.log 8 + Real.log (1 + |t|) := by
      calc
        Real.log (8 + |t|) ≤ Real.log (8 * (1 + |t|)) := Real.log_le_log (by positivity) h8u
        _ = Real.log 8 + Real.log (1 + |t|) := Real.log_mul (by norm_num) (by positivity)
    have hlog8 : Real.log 8 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hlog_rpow : Real.log (1 + |t|) ≤ 20 * (1 + |t|) ^ (1 / 20 : ℝ) := by
      have hr := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + |t|) (1 / 20 : ℝ))
      rw [Real.log_rpow (by linarith)] at hr
      linarith
    have hr1 : 1 ≤ (1 + |t|) ^ (1 / 20 : ℝ) := Real.one_le_rpow hu (by norm_num)
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity))]
  calc
    Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))
      ≤ (40 * (1 + |t|) ^ (1 / 20 : ℝ)) * (1 + |t|) ^ (-(11 / 10 : ℝ)) := by gcongr
    _ = 40 * ((1 + |t|) ^ (1 / 20 : ℝ) * (1 + |t|) ^ (-(11 / 10 : ℝ))) := by ring
    _ = 40 * (1 + |t|) ^ (-(21 / 20 : ℝ)) := by
        rw [← Real.rpow_add (by linarith)]
        norm_num

/-- Continuity of a vertical-line integrand on `Re(s) = σ` (`0 < σ`, `σ ≠ 1`). -/
lemma continuous_vertical_integrand_aux {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (hgnz : ∀ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Continuous (fun t : ℝ =>
      (-logDeriv g ((σ : ℂ) + (t : ℂ) * Complex.I) +
        1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) *
      G2C1Smoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let γ : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  have hline : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hz1_ne : γ t - 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp [γ] at this
    exact hσ1 (sub_eq_zero.mp this)
  have hd_g : DifferentiableAt ℂ g (γ t) := hg (γ t)
  have hd_dg : DifferentiableAt ℂ (deriv g) (γ t) := (hg.analyticAt (γ t)).deriv.differentiableAt
  have hd_log : DifferentiableAt ℂ (logDeriv g) (γ t) := by
    show DifferentiableAt ℂ (fun w => deriv g w / g w) (γ t)
    exact hd_dg.div hd_g (hgnz t)
  have hd_pole : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / (w - 1)) (γ t) :=
    (differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) hz1_ne
  have hd_kern : DifferentiableAt ℂ (G2C1Smoothing.kernel x h) (γ t) :=
    (G2C1Smoothing.kernel_analytic hx hh (γ t) (by show 0 < (γ t).re; simp [γ, hσ0])).differentiableAt
  exact ((hd_log.neg.add hd_pole).mul hd_kern).continuousAt.comp hline.continuousAt

end ContourBounds

end G2C1Beal55Split
