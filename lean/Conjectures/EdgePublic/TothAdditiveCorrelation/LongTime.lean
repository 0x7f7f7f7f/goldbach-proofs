import Conjectures.EdgePublic.TothAdditiveCorrelation.Defs

namespace TothAddCorrProof
noncomputable section
open scoped Classical

private def lt_inner (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (max x (1 - x))..1, (g x - g y) * (g x - g y) * Real.exp (-2 * t * x * y)

private lemma lt_exists_bound (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (g x - g y) * (g x - g y) ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨(2 * max C 0) ^ 2, sq_nonneg _, fun x hx y hy => ?_⟩
  have hx' : |g x| ≤ max C 0 := le_trans (hC x hx) (le_max_left C 0)
  have hy' : |g y| ≤ max C 0 := le_trans (hC y hy) (le_max_left C 0)
  have hdiff : |g x - g y| ≤ 2 * max C 0 := by
    calc |g x - g y| ≤ |g x| + |g y| := abs_sub (g x) (g y)
      _ ≤ max C 0 + max C 0 := add_le_add hx' hy'
      _ = 2 * max C 0 := by ring
  calc (g x - g y) * (g x - g y) = |g x - g y| ^ 2 := by rw [sq_abs, sq]
    _ ≤ (2 * max C 0) ^ 2 := by
        nlinarith [abs_nonneg (g x - g y), le_max_right C 0]

private lemma lt_max_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    max x (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_trans hx.1 (le_max_left _ _), max_le hx.2 ?_⟩
  linarith [hx.1]

private lemma lt_abs_max_sub_max_le (x x₀ : ℝ) :
    |max x₀ (1 - x₀) - max x (1 - x)| ≤ |x - x₀| := by
  rcases le_total x (1 - x) with hx | hx <;> rcases le_total x₀ (1 - x₀) with hx₀ | hx₀
  · rw [max_eq_right hx, max_eq_right hx₀]
    rw [show (1 - x₀) - (1 - x) = x - x₀ by ring]
  · rw [max_eq_right hx, max_eq_left hx₀]
    rw [abs_le]
    constructor
    · have : -(x - x₀) ≤ |x - x₀| := neg_le_abs (x - x₀)
      linarith
    · have : x₀ - x ≤ |x - x₀| := by rw [abs_sub_comm]; exact le_abs_self _
      have : x - x₀ ≤ |x - x₀| := le_abs_self _
      linarith
  · rw [max_eq_left hx, max_eq_right hx₀]
    rw [abs_le]
    have h1 : x - x₀ ≤ |x - x₀| := le_abs_self (x - x₀)
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hx, max_eq_left hx₀]
    rw [abs_sub_comm]

private lemma lt_continuousOn_inner (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (lt_inner g t) (Set.Icc 0 1) := by
  let φ : ℝ × ℝ → ℝ := fun p => (g p.1 - g p.2) * (g p.1 - g p.2) * Real.exp (-2 * t * p.1 * p.2)
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hg.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => g p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hg.comp continuous_snd.continuousOn (fun p hp => hp.2)
    have h3 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-2 * t * p.1 * p.2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      fun_prop
    exact ((h1.sub h2).mul (h1.sub h2)).mul h3
  have hφ_uc : UniformContinuousOn φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hφ_cont
  obtain ⟨M, hM0, hM⟩ := lt_exists_bound g hg
  have hφ_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖φ (x, y)‖ ≤ M := by
    intro x hx y hy
    have hnonneg : 0 ≤ φ (x, y) := mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    have hexp : Real.exp (-2 * t * x * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hxy : 0 ≤ x * y := mul_nonneg hx.1 hy.1
      nlinarith
    calc (g x - g y) * (g x - g y) * Real.exp (-2 * t * x * y)
        ≤ M * 1 := mul_le_mul (hM x hx y hy) hexp (Real.exp_pos _).le hM0
      _ = M := mul_one M
  have hφ_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun y => φ (x, y)) MeasureTheory.volume a b := by
    intro x hx a ha b hb
    have hcont_y : ContinuousOn (fun y => φ (x, y)) (Set.Icc 0 1) :=
      hφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
    exact (hcont_y.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hφ_uc (ε / 2) (half_pos hε)
  let δ := min δ₁ (ε / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
  let a := max x (1 - x)
  let a₀ := max x₀ (1 - x₀)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := lt_max_mem_Icc hx
  have ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1 := lt_max_mem_Icc hx₀
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsplit : lt_inner g t x = (∫ y in a..a₀, φ (x, y)) + (∫ y in a₀..1, φ (x, y)) := by
    change ∫ y in a..1, φ (x, y) = _
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hφ_int x hx a ha a₀ ha₀) (hφ_int x hx a₀ ha₀ 1 h1mem)).symm
  have hdiff_eq : lt_inner g t x - lt_inner g t x₀ =
      (∫ y in a..a₀, φ (x, y)) + (∫ y in a₀..1, (φ (x, y) - φ (x₀, y))) := by
    rw [hsplit]
    have hsub : (∫ y in a₀..1, φ (x, y)) - lt_inner g t x₀ =
        ∫ y in a₀..1, (φ (x, y) - φ (x₀, y)) := by
      change (∫ y in a₀..1, φ (x, y)) - (∫ y in a₀..1, φ (x₀, y)) = _
      exact (intervalIntegral.integral_sub
        (hφ_int x hx a₀ ha₀ 1 h1mem) (hφ_int x₀ hx₀ a₀ ha₀ 1 h1mem)).symm
    linarith
  rw [Real.dist_eq, hdiff_eq]
  have hterm1 : |∫ y in a..a₀, φ (x, y)| < ε / 2 := by
    have hle : ‖∫ y in a..a₀, φ (x, y)‖ ≤ M * |a₀ - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
        have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ha ha₀ (Set.Ioc_subset_Icc_self hy)
        exact hφ_bound x hx y hy')
    rw [Real.norm_eq_abs] at hle
    have habs : |a₀ - a| ≤ |x - x₀| := lt_abs_max_sub_max_le x x₀
    have hdist2 : |x - x₀| < ε / (2 * (M + 1)) := by
      rw [← Real.dist_eq]
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    have hM1 : 0 < M + 1 := by linarith
    calc |∫ y in a..a₀, φ (x, y)| ≤ M * |a₀ - a| := hle
      _ ≤ M * |x - x₀| := mul_le_mul_of_nonneg_left habs hM0
      _ ≤ (M + 1) * |x - x₀| := by nlinarith [abs_nonneg (x - x₀)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hdist2 hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  have hterm2 : |∫ y in a₀..1, (φ (x, y) - φ (x₀, y))| ≤ ε / 2 := by
    have hle : ‖∫ y in a₀..1, (φ (x, y) - φ (x₀, y))‖ ≤ (ε / 2) * |1 - a₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
        have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ha₀ h1mem (Set.Ioc_subset_Icc_self hy)
        have hpdist : dist (x, y) (x₀, y) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hlt := hδ₁ (x, y) ⟨hx, hy'⟩ (x₀, y) ⟨hx₀, hy'⟩ hpdist
        rw [Real.dist_eq] at hlt
        exact le_of_lt hlt)
    rw [Real.norm_eq_abs] at hle
    have h1a₀ : |1 - a₀| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ha₀.2])]
      linarith [ha₀.1]
    calc |∫ y in a₀..1, (φ (x, y) - φ (x₀, y))| ≤ (ε / 2) * |1 - a₀| := hle
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left h1a₀ (by positivity)
      _ = ε / 2 := mul_one _
  calc |(∫ y in a..a₀, φ (x, y)) + (∫ y in a₀..1, (φ (x, y) - φ (x₀, y)))|
      ≤ |∫ y in a..a₀, φ (x, y)| + |∫ y in a₀..1, (φ (x, y) - φ (x₀, y))| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
    _ = ε := add_halves ε

private lemma lt_integral_x_exp (a δ : ℝ) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..δ, x * Real.exp (-a * x) =
      (1 - (a * δ + 1) * Real.exp (-a * δ)) / a ^ 2 := by
  let F : ℝ → ℝ := fun x => -((a * x + 1) / a ^ 2) * Real.exp (-a * x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt F (x * Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -((a * u + 1) / a ^ 2)) (-(a / a ^ 2)) x := by
      have ha1 : HasDerivAt (fun u : ℝ => a * u + 1) a x := by
        simpa using (hasDerivAt_id x).const_mul a |>.add_const (1 : ℝ)
      exact (ha1.div_const (a ^ 2)).neg
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-a * u)) (Real.exp (-a * x) * (-a)) x := by
      have ha2 : HasDerivAt (fun u : ℝ => -a * u) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      exact ha2.exp
    have hmul := h1.mul h2
    convert hmul using 1
    field_simp [ha.ne']
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * Real.exp (-a * x)) MeasureTheory.volume 0 δ :=
    (by fun_prop : Continuous (fun x : ℝ => x * Real.exp (-a * x))).intervalIntegrable 0 δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, zero_add, Real.exp_zero, mul_one]
  field_simp [ha.ne']
  ring

private lemma lt_tendsto_poly_exp_zero (k : ℕ) (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp : Filter.Tendsto (fun t : ℝ => (c * t) ^ k * Real.exp (-(c * t))) Filter.atTop (nhds 0) :=
    hbase.comp (Filter.tendsto_id.const_mul_atTop hc)
  have hscaled := hcomp.const_mul ((c ^ k)⁻¹)
  simp only [mul_zero] at hscaled
  refine hscaled.congr fun t => ?_
  have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
  rw [mul_pow, show -(c * t) = -c * t by ring]
  field_simp [hck]

private lemma lt_tendsto_scaled_x_exp (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    Filter.Tendsto (fun t : ℝ => t ^ 2 * ∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * c * t) * x))
      Filter.atTop (nhds (1 / (4 * c ^ 2))) := by
  have h1 : Filter.Tendsto (fun t : ℝ => t * Real.exp (-(2 * c * δ) * t)) Filter.atTop (nhds 0) := by
    simpa [pow_one] using lt_tendsto_poly_exp_zero 1 (2 * c * δ) (by positivity)
  have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * c * δ) * t)) Filter.atTop (nhds 0) := by
    simpa [pow_zero] using lt_tendsto_poly_exp_zero 0 (2 * c * δ) (by positivity)
  have hlim : Filter.Tendsto
      (fun t : ℝ => (1 - (2 * c * δ * (t * Real.exp (-(2 * c * δ) * t)) +
        Real.exp (-(2 * c * δ) * t))) / (4 * c ^ 2))
      Filter.atTop (nhds (1 / (4 * c ^ 2))) := by
    have hcomb := (((h1.const_mul (2 * c * δ)).add h0).const_sub 1).div_const (4 * c ^ 2)
    simpa using hcomb
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [lt_integral_x_exp (2 * c * t) δ (by positivity)]
  have hexp : -(2 * c * t) * δ = -(2 * c * δ) * t := by ring
  rw [hexp]
  field_simp [hc.ne', ht.ne']
  ring

private lemma lt_tail_bound (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, (g x - g y) * (g x - g y) ≤ M)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ ∫ x in δ..1, lt_inner g t x ∧
      ∫ x in δ..1, lt_inner g t x ≤ M * Real.exp (-δ * t) := by
  have hinner : ∀ x ∈ Set.Icc δ 1,
      0 ≤ lt_inner g t x ∧ lt_inner g t x ≤ M * Real.exp (-δ * t) := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hδ0.le hx.1, hx.2⟩
    have ha01 : max x (1 - x) ∈ Set.Icc (0 : ℝ) 1 := lt_max_mem_Icc hx01
    have ha_half : (1 / 2 : ℝ) ≤ max x (1 - x) := by
      rcases le_total x (1 / 2 : ℝ) with h | h
      · exact le_trans (by linarith) (le_max_right x (1 - x))
      · exact le_trans h (le_max_left x (1 - x))
    have hcont_y : ContinuousOn
        (fun y => (g x - g y) * (g x - g y) * Real.exp (-2 * t * x * y))
        (Set.Icc (max x (1 - x)) 1) := by
      have hg_y : ContinuousOn g (Set.Icc (max x (1 - x)) 1) :=
        hg.mono (Set.Icc_subset_Icc ha01.1 le_rfl)
      have hexp_y : ContinuousOn (fun y => Real.exp (-2 * t * x * y))
          (Set.Icc (max x (1 - x)) 1) := by fun_prop
      exact ((continuousOn_const.sub hg_y).mul (continuousOn_const.sub hg_y)).mul hexp_y
    constructor
    · refine intervalIntegral.integral_nonneg ha01.2 fun y hy => ?_
      exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
    · have hle : lt_inner g t x ≤ ∫ _y in (max x (1 - x))..1, M * Real.exp (-δ * t) := by
        refine intervalIntegral.integral_mono_on ha01.2
          (hcont_y.intervalIntegrable_of_Icc ha01.2) intervalIntegrable_const fun y hy => ?_
        have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha01.1 hy.1, hy.2⟩
        have hy_half : (1 / 2 : ℝ) ≤ y := le_trans ha_half hy.1
        have hxy : δ / 2 ≤ x * y := by nlinarith [hx.1, hy_half, hδ0]
        have hexp : Real.exp (-2 * t * x * y) ≤ Real.exp (-δ * t) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        exact mul_le_mul (hM x hx01 y hy01) hexp (Real.exp_pos _).le hM0
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hlen : 1 - max x (1 - x) ≤ 1 := by linarith [ha01.1]
      calc lt_inner g t x ≤ (1 - max x (1 - x)) * (M * Real.exp (-δ * t)) := hle
        _ ≤ 1 * (M * Real.exp (-δ * t)) :=
            mul_le_mul_of_nonneg_right hlen (mul_nonneg hM0 (Real.exp_pos _).le)
        _ = M * Real.exp (-δ * t) := one_mul _
  have hcont_x : ContinuousOn (lt_inner g t) (Set.Icc δ 1) :=
    (lt_continuousOn_inner g hg t ht).mono (Set.Icc_subset_Icc hδ0.le le_rfl)
  constructor
  · exact intervalIntegral.integral_nonneg hδ1 fun x hx => (hinner x hx).1
  · have hle : ∫ x in δ..1, lt_inner g t x ≤ ∫ _x in δ..1, M * Real.exp (-δ * t) :=
      intervalIntegral.integral_mono_on hδ1 (hcont_x.intervalIntegrable_of_Icc hδ1)
        intervalIntegrable_const fun x hx => (hinner x hx).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : 1 - δ ≤ 1 := by linarith
    calc ∫ x in δ..1, lt_inner g t x ≤ (1 - δ) * (M * Real.exp (-δ * t)) := hle
      _ ≤ 1 * (M * Real.exp (-δ * t)) :=
          mul_le_mul_of_nonneg_right hlen (mul_nonneg hM0 (Real.exp_pos _).le)
      _ = M * Real.exp (-δ * t) := one_mul _

private lemma lt_head_bounds (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (δ c_lo c_hi : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hc_hi0 : 0 ≤ c_hi)
    (hbounds : ∀ x ∈ Set.Icc (0 : ℝ) δ, ∀ y ∈ Set.Icc (1 - δ) 1,
      c_lo ≤ (g x - g y) * (g x - g y) ∧ (g x - g y) * (g x - g y) ≤ c_hi)
    (t : ℝ) (ht : 0 ≤ t) :
    c_lo * (∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * 1 * t) * x)) ≤
      ∫ x in (0 : ℝ)..δ, lt_inner g t x ∧
    ∫ x in (0 : ℝ)..δ, lt_inner g t x ≤
      c_hi * (∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * (1 - δ) * t) * x)) := by
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      c_lo * (x * Real.exp (-(2 * 1 * t) * x)) ≤ lt_inner g t x ∧
      lt_inner g t x ≤ c_hi * (x * Real.exp (-(2 * (1 - δ) * t) * x)) := by
    intro x hx
    have hmax : max x (1 - x) = 1 - x := max_eq_right (by linarith [hx.2, hδ4])
    have hx_le : 1 - x ≤ 1 := by linarith [hx.1]
    have h1x_nonneg : 0 ≤ 1 - x := by linarith [hx.2, hδ4]
    have hcont_y : ContinuousOn
        (fun y => (g x - g y) * (g x - g y) * Real.exp (-2 * t * x * y))
        (Set.Icc (1 - x) 1) := by
      have hg_y : ContinuousOn g (Set.Icc (1 - x) 1) :=
        hg.mono (Set.Icc_subset_Icc h1x_nonneg le_rfl)
      have hexp_y : ContinuousOn (fun y => Real.exp (-2 * t * x * y)) (Set.Icc (1 - x) 1) := by
        fun_prop
      exact ((continuousOn_const.sub hg_y).mul (continuousOn_const.sub hg_y)).mul hexp_y
    have hint_y : IntervalIntegrable
        (fun y => (g x - g y) * (g x - g y) * Real.exp (-2 * t * x * y))
        MeasureTheory.volume (1 - x) 1 :=
      hcont_y.intervalIntegrable_of_Icc hx_le
    constructor
    · have hle : ∫ _y in (1 - x)..1, c_lo * Real.exp (-(2 * 1 * t) * x) ≤
          ∫ y in (1 - x)..1, (g x - g y) * (g x - g y) * Real.exp (-2 * t * x * y) := by
        refine intervalIntegral.integral_mono_on hx_le intervalIntegrable_const hint_y fun y hy => ?_
        have hy' : y ∈ Set.Icc (1 - δ) 1 := ⟨by linarith [hx.2, hy.1], hy.2⟩
        have hlo := (hbounds x hx y hy').1
        rcases le_or_gt c_lo 0 with hclo | hclo
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hclo (Real.exp_pos _).le)
            (mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
        · have hexp : Real.exp (-(2 * 1 * t) * x) ≤ Real.exp (-2 * t * x * y) := by
            apply Real.exp_le_exp.mpr
            have htx : 0 ≤ t * x := mul_nonneg ht hx.1
            nlinarith [hy.2]
          exact mul_le_mul hlo hexp (Real.exp_pos _).le (le_trans hclo.le hlo)
      rw [lt_inner, hmax]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      simpa [show (1 : ℝ) - (1 - x) = x by ring, mul_left_comm, mul_comm] using hle
    · have hle : ∫ y in (1 - x)..1, (g x - g y) * (g x - g y) * Real.exp (-2 * t * x * y) ≤
          ∫ _y in (1 - x)..1, c_hi * Real.exp (-(2 * (1 - δ) * t) * x) := by
        refine intervalIntegral.integral_mono_on hx_le hint_y intervalIntegrable_const fun y hy => ?_
        have hy' : y ∈ Set.Icc (1 - δ) 1 := ⟨by linarith [hx.2, hy.1], hy.2⟩
        have hhi := (hbounds x hx y hy').2
        have hexp : Real.exp (-2 * t * x * y) ≤ Real.exp (-(2 * (1 - δ) * t) * x) := by
          apply Real.exp_le_exp.mpr
          have htx : 0 ≤ t * x := mul_nonneg ht hx.1
          nlinarith [hy'.1]
        exact mul_le_mul hhi hexp (Real.exp_pos _).le hc_hi0
      rw [lt_inner, hmax]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      simpa [show (1 : ℝ) - (1 - x) = x by ring, mul_left_comm, mul_comm] using hle
  have hcont_x : ContinuousOn (lt_inner g t) (Set.Icc 0 δ) :=
    (lt_continuousOn_inner g hg t ht).mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have hint_x : IntervalIntegrable (lt_inner g t) MeasureTheory.volume 0 δ :=
    hcont_x.intervalIntegrable_of_Icc hδ0.le
  constructor
  · have hmono : ∫ x in (0 : ℝ)..δ, c_lo * (x * Real.exp (-(2 * 1 * t) * x)) ≤
        ∫ x in (0 : ℝ)..δ, lt_inner g t x := by
      refine intervalIntegral.integral_mono_on hδ0.le ?_ hint_x fun x hx => (hinner x hx).1
      exact (by fun_prop : Continuous fun x : ℝ => c_lo * (x * Real.exp (-(2 * 1 * t) * x))).intervalIntegrable 0 δ
    rwa [intervalIntegral.integral_const_mul] at hmono
  · have hmono : ∫ x in (0 : ℝ)..δ, lt_inner g t x ≤
        ∫ x in (0 : ℝ)..δ, c_hi * (x * Real.exp (-(2 * (1 - δ) * t) * x)) := by
      refine intervalIntegral.integral_mono_on hδ0.le hint_x ?_ fun x hx => (hinner x hx).2
      exact (by fun_prop : Continuous fun x : ℝ => c_hi * (x * Real.exp (-(2 * (1 - δ) * t) * x))).intervalIntegrable 0 δ
    rwa [intervalIntegral.integral_const_mul] at hmono

theorem corr_kernel_asymptotic (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
    Filter.Tendsto (fun t : ℝ => t ^ 2 * corrKernel g g t) Filter.atTop
      (nhds ((g 1 - g 0) ^ 2 / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L : ℝ := (g 1 - g 0) ^ 2
  have hL0 : 0 ≤ L := sq_nonneg _
  obtain ⟨M, hM0, hM⟩ := lt_exists_bound g hg
  let ψ : ℝ × ℝ → ℝ := fun p => (g p.1 - g p.2) * (g p.1 - g p.2)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hg.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => g p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hg.comp continuous_snd.continuousOn (fun p hp => hp.2)
    exact (h1.sub h2).mul (h1.sub h2)
  have h01_mem : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hψ_cwa : ContinuousWithinAt ψ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (0, 1) :=
    hψ_cont (0, 1) h01_mem
  obtain ⟨δ_cont, hδ_cont_pos, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hψ_cwa ε hε
  let δ := min (min (1 / 4 : ℝ) (ε / (L + 4 * ε))) (δ_cont / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (half_pos hδ_cont_pos)
  have hδ4 : δ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_alg : δ ≤ ε / (L + 4 * ε) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_c : δ < δ_cont := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_cont_pos)
  have hbounds : ∀ x ∈ Set.Icc (0 : ℝ) δ, ∀ y ∈ Set.Icc (1 - δ) 1,
      L - ε ≤ (g x - g y) * (g x - g y) ∧ (g x - g y) * (g x - g y) ≤ L + ε := by
    intro x hx y hy
    have hxy_mem : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨hx.1, le_trans hx.2 (by linarith)⟩, ⟨by linarith [hy.1], hy.2⟩⟩
    have hdist : dist (x, y) ((0 : ℝ), (1 : ℝ)) < δ_cont := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      have hxabs : |x| ≤ δ := by rw [abs_of_nonneg hx.1]; exact hx.2
      have hyabs : |y - 1| ≤ δ := by
        rw [abs_of_nonpos (by linarith [hy.2])]
        linarith [hy.1]
      exact lt_of_le_of_lt (max_le hxabs hyabs) hδ_c
    have hψlt := hδ_cont hxy_mem hdist
    rw [Real.dist_eq] at hψlt
    have hψ01 : ψ (0, 1) = L := by dsimp [ψ, L]; ring
    rw [hψ01] at hψlt
    have habs := abs_lt.mp hψlt
    exact ⟨by linarith, by linarith⟩
  have hlo_lim : Filter.Tendsto
      (fun t : ℝ => (L - ε) * (t ^ 2 * ∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * 1 * t) * x)))
      Filter.atTop (nhds ((L - ε) / 4)) := by
    have h := (lt_tendsto_scaled_x_exp 1 δ zero_lt_one hδ_pos).const_mul (L - ε)
    simpa [one_pow, mul_one, mul_div_assoc, div_eq_mul_inv] using h
  have hhi_lim : Filter.Tendsto
      (fun t : ℝ => (L + ε) * (t ^ 2 * ∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * (1 - δ) * t) * x)) +
        M * (t ^ 2 * Real.exp (-δ * t)))
      Filter.atTop (nhds ((L + ε) / (4 * (1 - δ) ^ 2))) := by
    have h1 := (lt_tendsto_scaled_x_exp (1 - δ) δ (by linarith) hδ_pos).const_mul (L + ε)
    have h2 := (lt_tendsto_poly_exp_zero 2 δ hδ_pos).const_mul M
    have hadd := h1.add h2
    simpa [mul_zero, add_zero, mul_div_assoc, div_eq_mul_inv] using hadd
  have hlo_gt : L / 4 - ε < (L - ε) / 4 := by linarith
  have hhi_lt : (L + ε) / (4 * (1 - δ) ^ 2) < L / 4 + ε := by
    have h1δ : 0 < 1 - δ := by linarith
    have hden : 0 < 4 * (1 - δ) ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    have hδmul : δ * (L + 4 * ε) ≤ ε := (le_div_iff₀ (by positivity)).mp hδ_alg
    have hsq : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith
    nlinarith
  have hev_lo : ∀ᶠ t : ℝ in Filter.atTop,
      L / 4 - ε < (L - ε) * (t ^ 2 * ∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * 1 * t) * x)) :=
    hlo_lim.eventually (Ioi_mem_nhds hlo_gt)
  have hev_hi : ∀ᶠ t : ℝ in Filter.atTop,
      (L + ε) * (t ^ 2 * ∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * (1 - δ) * t) * x)) +
        M * (t ^ 2 * Real.exp (-δ * t)) < L / 4 + ε :=
    hhi_lim.eventually (Iio_mem_nhds hhi_lt)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hev_lo, hev_hi] with t ht hlo_t hhi_t
  have hcont_t := lt_continuousOn_inner g hg t ht
  have hint_head : IntervalIntegrable (lt_inner g t) MeasureTheory.volume 0 δ :=
    (hcont_t.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hδ_pos.le
  have hint_tail : IntervalIntegrable (lt_inner g t) MeasureTheory.volume δ 1 :=
    (hcont_t.mono (Set.Icc_subset_Icc hδ_pos.le le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit : corrKernel g g t =
      (∫ x in (0 : ℝ)..δ, lt_inner g t x) + (∫ x in δ..1, lt_inner g t x) := by
    change ∫ x in (0 : ℝ)..1, lt_inner g t x = _
    exact (intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail).symm
  have htail := lt_tail_bound g hg M hM0 hM δ hδ_pos (by linarith) t ht
  have hhead := lt_head_bounds g hg δ (L - ε) (L + ε) hδ_pos hδ4 (by linarith) hbounds t ht
  have hlower : L / 4 - ε < t ^ 2 * corrKernel g g t := by
    rw [hsplit, mul_add]
    have h1 : (L - ε) * (t ^ 2 * ∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * 1 * t) * x)) ≤
        t ^ 2 * ∫ x in (0 : ℝ)..δ, lt_inner g t x := by
      have := mul_le_mul_of_nonneg_left hhead.1 (sq_nonneg t)
      linarith
    have h2 : 0 ≤ t ^ 2 * ∫ x in δ..1, lt_inner g t x := mul_nonneg (sq_nonneg t) htail.1
    exact lt_of_lt_of_le hlo_t (le_trans h1 (le_add_of_nonneg_right h2))
  have hupper : t ^ 2 * corrKernel g g t < L / 4 + ε := by
    rw [hsplit, mul_add]
    have h1 : t ^ 2 * ∫ x in (0 : ℝ)..δ, lt_inner g t x ≤
        (L + ε) * (t ^ 2 * ∫ x in (0 : ℝ)..δ, x * Real.exp (-(2 * (1 - δ) * t) * x)) := by
      have := mul_le_mul_of_nonneg_left hhead.2 (sq_nonneg t)
      linarith
    have h2 : t ^ 2 * ∫ x in δ..1, lt_inner g t x ≤ M * (t ^ 2 * Real.exp (-δ * t)) := by
      have := mul_le_mul_of_nonneg_left htail.2 (sq_nonneg t)
      linarith
    exact lt_of_le_of_lt (add_le_add h1 h2) hhi_t
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end
end TothAddCorrProof
