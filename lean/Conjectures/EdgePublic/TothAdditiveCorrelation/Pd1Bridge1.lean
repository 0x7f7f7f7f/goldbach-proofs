import Conjectures.EdgePublic.TothAdditiveCorrelation.Defs

namespace TothAddCorrProof
noncomputable section
open scoped Classical

/-! ### Section 1: Beta integral, Lipschitz Riemann sums, and Cesaro mean -/

lemma pb_beta_integral (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp [ha1, hfac]
    norm_num
  | succ b ih =>
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ => (1 - x) ^ (b + 1))
      (u' := fun x : ℝ => -((b + 1 : ℝ) * (1 - x) ^ b))
      (v := fun x : ℝ => x ^ (a + 1) / (a + 1 : ℝ))
      (v' := fun x : ℝ => x ^ a)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        have h2 := h1.pow (b + 1)
        convert h2 using 1
        push_cast
        ring)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1)) ((a + 1 : ℝ) * x ^ a) x := by
          simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (a + 1) x
        have h2 := h1.div_const (a + 1 : ℝ)
        have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
        convert h2 using 1
        field_simp [ha1])
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hcomm : (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (b + 1) * x ^ a := by
      congr 1; ext x; ring
    rw [hcomm, hparts]
    have h0 : (1 - (1 : ℝ)) ^ (b + 1) * ((1 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) -
        (1 - (0 : ℝ)) ^ (b + 1) * ((0 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) = 0 := by
      simp
    rw [h0, zero_sub]
    have hneg : -(∫ x in (0 : ℝ)..1, -((b + 1 : ℝ) * (1 - x) ^ b) * (x ^ (a + 1) / (a + 1 : ℝ))) =
        ((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hneg, ih (a + 1)]
    have hcast : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hcast]
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [ha1, hden]

lemma pb_pow_lipschitz (k : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdecomp : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hdecomp]
    calc |(x - y) * x ^ k + y * (x ^ k - y ^ k)|
        ≤ |(x - y) * x ^ k| + |y * (x ^ k - y ^ k)| := abs_add_le _ _
      _ = |x - y| * |x ^ k| + |y| * |x ^ k - y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ |x - y| * 1 + 1 * ((k : ℝ) * |x - y|) := by
          have hxpow : |x ^ k| ≤ 1 := by
            rw [abs_of_nonneg (pow_nonneg hx.1 k)]
            exact pow_le_one₀ hx.1 hx.2
          have hy1 : |y| ≤ 1 := by
            rw [abs_of_nonneg hy.1]
            exact hy.2
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

lemma pb_riemann_sum_err {q : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcont : ContinuousOn q (Set.Icc (0 : ℝ) 1))
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |q x - q y| ≤ M * |x - y|)
    {L : ℕ} (hL : 0 < L) :
    |(∑ d ∈ Finset.range L, q ((d : ℝ) / (L : ℝ))) / (L : ℝ) - ∫ t in (0 : ℝ)..1, q t| ≤
      M / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let a : ℕ → ℝ := fun d => (d : ℝ) / (L : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haL : a L = 1 := by simp [a, hLpos.ne']
  have hint_sub : ∀ d < L, IntervalIntegrable q MeasureTheory.volume (a d) (a (d + 1)) := by
    intro d hd
    apply ContinuousOn.intervalIntegrable
    refine hcont.mono ?_
    rw [Set.uIcc_of_le]
    · intro t ht
      refine ⟨le_trans (by positivity) ht.1, le_trans ht.2 ?_⟩
      simp only [a]
      rw [div_le_one hLpos]
      exact_mod_cast hd
    · simp only [a]
      gcongr
      exact_mod_cast Nat.le_succ d
  have hsplit : ∑ d ∈ Finset.range L, ∫ t in a d..a (d + 1), q t = ∫ t in (0 : ℝ)..1, q t := by
    rw [← ha0, ← haL]
    exact intervalIntegral.sum_integral_adjacent_intervals hint_sub
  have hterm : ∀ d ∈ Finset.range L,
      q (a d) / (L : ℝ) = ∫ _ in a d..a (d + 1), q (a d) := by
    intro d _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : a (d + 1) - a d = 1 / (L : ℝ) := by
      simp only [a]
      push_cast
      ring
    rw [hdiff]
    ring
  rw [← hsplit, Finset.sum_div]
  have hsub : (∑ d ∈ Finset.range L, q (a d) / (L : ℝ)) -
      ∑ d ∈ Finset.range L, ∫ t in a d..a (d + 1), q t =
      ∑ d ∈ Finset.range L, ∫ t in a d..a (d + 1), (q (a d) - q t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hterm d hd, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub d (Finset.mem_range.mp hd))]
  rw [hsub]
  calc |∑ d ∈ Finset.range L, ∫ t in a d..a (d + 1), (q (a d) - q t)|
      ≤ ∑ d ∈ Finset.range L, |∫ t in a d..a (d + 1), (q (a d) - q t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.range L, (M / (L : ℝ)) * (1 / (L : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdL : d < L := Finset.mem_range.mp hd
        have hle : a d ≤ a (d + 1) := by
          simp only [a]; gcongr; exact_mod_cast Nat.le_succ d
        have hbound : ∀ t ∈ Set.uIoc (a d) (a (d + 1)), ‖q (a d) - q t‖ ≤ M / (L : ℝ) := by
          intro t ht
          rw [Set.uIoc_of_le hle] at ht
          have had_mem : a d ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            simp only [a]; rw [div_le_one hLpos]; exact_mod_cast hdL.le
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨le_trans had_mem.1 ht.1.le, le_trans ht.2 ?_⟩
            simp only [a]; rw [div_le_one hLpos]; exact_mod_cast hdL
          rw [Real.norm_eq_abs]
          calc |q (a d) - q t|
              ≤ M * |a d - t| := hlip _ had_mem _ ht_mem
            _ ≤ M * (1 / (L : ℝ)) := by
                gcongr
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
                have hdiff : a (d + 1) - a d = 1 / (L : ℝ) := by
                  simp only [a]; push_cast; ring
                linarith [ht.2]
            _ = M / (L : ℝ) := by ring
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        rw [Real.norm_eq_abs] at hnorm
        have hdiff : |a (d + 1) - a d| = 1 / (L : ℝ) := by
          have : a (d + 1) - a d = 1 / (L : ℝ) := by simp only [a]; push_cast; ring
          rw [this, abs_of_pos (by positivity)]
        rw [hdiff] at hnorm
        exact hnorm
    _ = M / (L : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hLpos.ne']

lemma pb_cesaro_zero {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, |ε k|) / (n : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hε' : Filter.Tendsto (fun k => |ε k|) Filter.atTop (nhds 0) := by
    simpa using hε.abs
  rw [Metric.tendsto_atTop] at hε'
  obtain ⟨N, hN⟩ := hε' (δ / 2) (by positivity)
  let S : ℝ := ∑ k ∈ Finset.range N, |ε k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / δ)
  refine ⟨max (N + 1) (M + 1), fun n hn => ?_⟩
  have hnN : N ≤ n := by omega
  have hnM : M < n := by omega
  have hn_pos : 0 < n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) hn0.le)]
  have hsplit : ∑ k ∈ Finset.range n, |ε k| =
      S + ∑ k ∈ Finset.Ico N n, |ε k| := by
    rw [← Finset.sum_range_add_sum_Ico _ hnN]
  rw [hsplit, add_div]
  have h1 : S / (n : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hn0]
    have hM' : 2 * S / δ < (n : ℝ) := lt_trans hM (by exact_mod_cast hnM)
    have h2S : 2 * S < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hM'
    linarith
  have h2 : (∑ k ∈ Finset.Ico N n, |ε k|) / (n : ℝ) ≤ δ / 2 := by
    calc (∑ k ∈ Finset.Ico N n, |ε k|) / (n : ℝ)
        ≤ (∑ _k ∈ Finset.Ico N n, (δ / 2)) / (n : ℝ) := by
          gcongr with k hk
          have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
          have := hN k hkN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at this
          exact this.le
      _ = ((n - N : ℕ) : ℝ) * (δ / 2) / (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (δ / 2) / (n : ℝ) := by
          gcongr
          exact_mod_cast Nat.sub_le n N
      _ = δ / 2 := by field_simp [hn0.ne']
  linarith

/-! ### Section 2: Product uniform law for U and a.e. simplex property of P -/

def pb_unif1 : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

instance pb_unif1_isProb : MeasureTheory.IsProbabilityMeasure pb_unif1 := by
  constructor
  simp [pb_unif1, Real.volume_Icc]

def pb_unifPi (m : ℕ) : MeasureTheory.Measure (Fin m → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin m => pb_unif1)

lemma pb_map_U_eq_unifPi
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (m : ℕ) :
    MeasureTheory.Measure.map (fun θ (i : Fin m) => U θ i.val) ν = pb_unifPi m := by
  have hUm : Measurable (fun θ (i : Fin m) => U θ i.val) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hU
  let C : Set (Set ℝ) := Set.range (Set.Iic : ℝ → Set ℝ)
  have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) := by
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact (@borel_eq_generateFrom_Iic ℝ _ _ _ _).symm
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, by ext x; simp [le_min_iff]⟩
  have hC_span : pb_unif1.FiniteSpanningSetsIn C :=
    { set := fun n => Set.Iic (n : ℝ)
      set_mem := fun n => ⟨(n : ℝ), rfl⟩
      finite := fun n => MeasureTheory.measure_lt_top pb_unif1 _
      spanning := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        exact exists_nat_ge x }
  symm
  refine MeasureTheory.Measure.pi_eq_generateFrom (fun _ => hC_gen) (fun _ => hC_pi)
    (fun _ => hC_span) ?_
  intro s hs
  choose a ha using hs
  have hs_eq : s = fun i => Set.Iic (a i) := funext fun i => (ha i).symm
  rw [hs_eq]
  have hmeas_pi : MeasurableSet (Set.univ.pi fun i => Set.Iic (a i)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Iic
  rw [MeasureTheory.Measure.map_apply hUm hmeas_pi]
  have hpre : (fun θ (i : Fin m) => U θ i.val) ⁻¹' (Set.univ.pi fun i => Set.Iic (a i)) =
      {θ | ∀ i : Fin m, U θ i.val ≤ a i} := by
    ext θ; simp [Pi.le_def]
  rw [hpre]
  by_cases hneg : ∃ i : Fin m, a i < 0
  · obtain ⟨i₀, hi₀⟩ := hneg
    have hempty : {θ | ∀ i : Fin m, U θ i.val ≤ a i} = ∅ := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, not_le.mpr (lt_trans hi₀ (hU01 θ i₀.val).1)⟩
    rw [hempty, MeasureTheory.measure_empty]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [pb_unif1, MeasureTheory.Measure.restrict_apply measurableSet_Iic]
    have hdisj : Set.Iic (a i₀) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [hdisj, MeasureTheory.measure_empty]
  · push_neg at hneg
    let t : Fin m → ℝ := fun i => min (a i) 1
    have ht_mem : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨le_min (hneg i) zero_le_one, min_le_right _ _⟩
    have hset_eq : {θ | ∀ i : Fin m, U θ i.val ≤ a i} = {θ | ∀ i : Fin m, U θ i.val ≤ t i} := by
      ext θ
      simp only [Set.mem_setOf_eq, t, le_min_iff]
      exact forall_congr' fun i => ⟨fun h => ⟨h, (hU01 θ i.val).2.le⟩, fun h => h.1⟩
    rw [hset_eq]
    have hlhs : ν {θ | ∀ i : Fin m, U θ i.val ≤ t i} = ENNReal.ofReal (∏ i : Fin m, t i) := by
      rw [← hUcdf m t ht_mem, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top ν _)]
    rw [hlhs]
    have hrhs_i : ∀ i : Fin m, pb_unif1 (Set.Iic (a i)) = ENNReal.ofReal (t i) := by
      intro i
      simp only [pb_unif1, MeasureTheory.Measure.restrict_apply measurableSet_Iic]
      have hinter : Set.Iic (a i) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (t i) := by
        ext x; simp [t, le_min_iff, and_comm, and_left_comm]
      rw [hinter, Real.volume_Icc, sub_zero]
    simp_rw [hrhs_i]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (ht_mem i).1)]

lemma pb_integral_prod_U
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (m : ℕ) (f : Fin m → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∫ θ, (∏ i : Fin m, f i (U θ i.val)) ∂ν = ∏ i : Fin m, ∫ u in (0 : ℝ)..1, f i u := by
  have hUm : Measurable (fun θ (i : Fin m) => U θ i.val) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hU
  have hFcont : Continuous (fun x : Fin m → ℝ => ∏ i : Fin m, f i (x i)) := by
    fun_prop
  have hmap := pb_map_U_eq_unifPi ν U hU hU01 hUcdf m
  have h1 : ∫ θ, (∏ i : Fin m, f i (U θ i.val)) ∂ν =
      ∫ x, (∏ i : Fin m, f i (x i)) ∂(pb_unifPi m) := by
    rw [← hmap, MeasureTheory.integral_map hUm.aemeasurable hFcont.aestronglyMeasurable]
  rw [h1, pb_unifPi, MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pb_unif1, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

def pb_gemW {Θ : Type} (U : Θ → ℕ → ℝ) (θ : Θ) (i : ℕ) : ℝ :=
  U θ i * ∏ j ∈ Finset.range i, (1 - U θ j)

lemma pb_gemW_pos {Θ : Type} (U : Θ → ℕ → ℝ) (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (θ : Θ) (i : ℕ) : 0 < pb_gemW U θ i := by
  unfold pb_gemW
  refine mul_pos (hU01 θ i).1 (Finset.prod_pos fun j _ => ?_)
  linarith [(hU01 θ j).2]

lemma pb_gemW_range_sum {Θ : Type} (U : Θ → ℕ → ℝ) (θ : Θ) (m : ℕ) :
    (∑ i ∈ Finset.range m, pb_gemW U θ i) + ∏ j ∈ Finset.range m, (1 - U θ j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hm : pb_gemW U θ m = U θ m * ∏ j ∈ Finset.range m, (1 - U θ j) := rfl
    rw [hm]
    linarith

lemma pb_gemW_summable {Θ : Type} (U : Θ → ℕ → ℝ) (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (θ : Θ) : Summable (pb_gemW U θ) := by
  refine summable_of_sum_range_le (c := 1) (fun i => (pb_gemW_pos U hU01 θ i).le) fun m => ?_
  have hprod : 0 ≤ ∏ j ∈ Finset.range m, (1 - U θ j) :=
    Finset.prod_nonneg fun j _ => by linarith [(hU01 θ j).2]
  linarith [pb_gemW_range_sum U θ m]

lemma pb_gemW_tsum_le_one {Θ : Type} (U : Θ → ℕ → ℝ) (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (θ : Θ) : ∑' i, pb_gemW U θ i ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun i => (pb_gemW_pos U hU01 θ i).le) fun m => ?_
  have hprod : 0 ≤ ∏ j ∈ Finset.range m, (1 - U θ j) :=
    Finset.prod_nonneg fun j _ => by linarith [(hU01 θ j).2]
  linarith [pb_gemW_range_sum U θ m]

lemma pb_gemW_tsum_ae_eq_one
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) :
    ∀ᵐ θ ∂ν, ∑' i, pb_gemW U θ i = 1 := by
  have hmeas_W : ∀ i, Measurable (fun θ => pb_gemW U θ i) := fun i =>
    ((measurable_pi_apply i).comp hU).mul
      (Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j).comp hU))
  have hmeas_tsum : Measurable (fun θ => ∑' i, pb_gemW U θ i) := by
    refine measurable_of_tendsto_metrizable (f := fun m θ => ∑ i ∈ Finset.range m, pb_gemW U θ i)
      (fun m => Finset.measurable_sum _ fun i _ => hmeas_W i) ?_
    rw [tendsto_pi_nhds]
    intro θ
    exact (pb_gemW_summable U hU01 θ).hasSum.tendsto_sum_nat
  have hdiff_nonneg : ∀ θ, 0 ≤ 1 - ∑' i, pb_gemW U θ i := fun θ =>
    sub_nonneg.mpr (pb_gemW_tsum_le_one U hU01 θ)
  have hdiff_int : MeasureTheory.Integrable (fun θ => 1 - ∑' i, pb_gemW U θ i) ν := by
    refine MeasureTheory.Integrable.of_bound (measurable_const.sub hmeas_tsum).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hdiff_nonneg θ)]
    have hnn : 0 ≤ ∑' i, pb_gemW U θ i := tsum_nonneg fun i => (pb_gemW_pos U hU01 θ i).le
    linarith
  have hint_le : ∀ m : ℕ, ∫ θ, (1 - ∑' i, pb_gemW U θ i) ∂ν ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    have hprod_eq : ∫ θ, (∏ j : Fin m, (1 - U θ j.val)) ∂ν = (1 / 2 : ℝ) ^ m := by
      rw [pb_integral_prod_U ν U hU hU01 hUcdf m (fun _ u => 1 - u) (fun _ => by fun_prop)]
      have h1 : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
        have hb := pb_beta_integral 0 1
        norm_num at hb
        exact hb
      simp [h1]
    have hprod_int : MeasureTheory.Integrable (fun θ => ∏ j : Fin m, (1 - U θ j.val)) ν := by
      refine MeasureTheory.Integrable.of_bound
        (Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j.val).comp hU)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => by linarith [(hU01 θ j.val).2])]
      exact Finset.prod_le_one₀ (fun j _ => by linarith [(hU01 θ j.val).2]) (fun j _ => by linarith [(hU01 θ j.val).1])
    rw [← hprod_eq]
    refine MeasureTheory.integral_mono hdiff_int hprod_int fun θ => ?_
    have hsum_le : ∑ i ∈ Finset.range m, pb_gemW U θ i ≤ ∑' i, pb_gemW U θ i :=
      (pb_gemW_summable U hU01 θ).sum_le_tsum (Finset.range m) (fun i _ => (pb_gemW_pos U hU01 θ i).le)
    have hfin : ∏ j : Fin m, (1 - U θ j.val) = ∏ j ∈ Finset.range m, (1 - U θ j) :=
      Fin.prod_univ_eq_prod_range (fun j => 1 - U θ j) m
    rw [hfin]
    linarith [pb_gemW_range_sum U θ m]
  have hint_zero : ∫ θ, (1 - ∑' i, pb_gemW U θ i) ∂ν = 0 := by
    refine le_antisymm ?_ (MeasureTheory.integral_nonneg hdiff_nonneg)
    refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall hint_le)
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg hdiff_nonneg hdiff_int).mp hint_zero
  filter_upwards [hae] with θ hθ
  simp only [Pi.zero_apply] at hθ
  linarith

/-! ### Section 3: Exact PD(1) distinct-index moments -/

def pb_suffixSum {r : ℕ} (a : Fin r → ℕ) (u : Fin r) : ℕ :=
  ∑ v : Fin r with u ≤ v, a v

def pb_strictSuffixSum {r : ℕ} (a : Fin r → ℕ) (u : Fin r) : ℕ :=
  ∑ v : Fin r with u < v, a v

lemma pb_suffixSum_eq_add {r : ℕ} (a : Fin r → ℕ) (u : Fin r) :
    pb_suffixSum a u = a u + pb_strictSuffixSum a u := by
  unfold pb_suffixSum pb_strictSuffixSum
  have hpart : (Finset.univ.filter fun v : Fin r => u ≤ v) =
      insert u (Finset.univ.filter fun v : Fin r => u < v) := by
    ext v; simp [le_iff_eq_or_lt, eq_comm]
  rw [hpart, Finset.sum_insert]
  simp

lemma pb_suffixSum_pos {r : ℕ} (a : Fin r → ℕ) (ha : ∀ u, 1 ≤ a u) (u : Fin r) :
    0 < pb_suffixSum a u := by
  rw [pb_suffixSum_eq_add]
  have := ha u
  omega

lemma pb_prod_suffix_telescope {r : ℕ} (a : Fin r → ℕ) :
    ∏ u : Fin r, ((pb_strictSuffixSum a u).factorial : ℝ) / ((pb_suffixSum a u).factorial : ℝ) =
      1 / ((∑ u : Fin r, a u).factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ]
    have h0_suf : pb_suffixSum a 0 = ∑ u : Fin (r + 1), a u := by
      unfold pb_suffixSum
      congr 1; ext v; simp
    have h0_str : pb_strictSuffixSum a 0 = ∑ u : Fin r, a u.succ := by
      unfold pb_strictSuffixSum
      have : (Finset.univ.filter fun v : Fin (r + 1) => (0 : Fin (r + 1)) < v) =
          Finset.univ.image Fin.succ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv
          refine ⟨v.pred (ne_of_gt hv), Fin.succ_pred _ _⟩
        · rintro ⟨w, rfl⟩
          exact Fin.succ_pos w
      rw [this, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    have hsucc : ∀ u : Fin r,
        pb_strictSuffixSum a u.succ = pb_strictSuffixSum (fun w => a w.succ) u ∧
        pb_suffixSum a u.succ = pb_suffixSum (fun w => a w.succ) u := by
      intro u
      constructor
      · unfold pb_strictSuffixSum
        have h1 : (Finset.univ.filter fun v : Fin (r + 1) => u.succ < v) =
            (Finset.univ.filter fun w : Fin r => u < w).image Fin.succ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hv
            have hv0 : v ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos u) hv)
            refine ⟨v.pred hv0, ?_, Fin.succ_pred v hv0⟩
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
            exact hv
          · rintro ⟨w, hw, rfl⟩
            exact Fin.succ_lt_succ_iff.mpr hw
        rw [h1, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
      · unfold pb_suffixSum
        have h1 : (Finset.univ.filter fun v : Fin (r + 1) => u.succ ≤ v) =
            (Finset.univ.filter fun w : Fin r => u ≤ w).image Fin.succ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hv
            have hv0 : v ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.succ_pos u) hv)
            refine ⟨v.pred hv0, ?_, Fin.succ_pred v hv0⟩
            rw [← Fin.succ_le_succ_iff, Fin.succ_pred]
            exact hv
          · rintro ⟨w, hw, rfl⟩
            exact Fin.succ_le_succ_iff.mpr hw
        rw [h1, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    have hrest : (∏ u : Fin r, ((pb_strictSuffixSum a u.succ).factorial : ℝ) /
        ((pb_suffixSum a u.succ).factorial : ℝ)) =
        1 / ((∑ u : Fin r, a u.succ).factorial : ℝ) := by
      have := ih (fun w => a w.succ)
      rw [← this]
      refine Finset.prod_congr rfl fun u _ => by rw [(hsucc u).1, (hsucc u).2]
    rw [hrest, h0_suf, h0_str]
    have hf1 : ((∑ u : Fin r, a u.succ).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((∑ u : Fin (r + 1), a u).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf1, hf2]

lemma pb_perm_suffix_inv_sum {r : ℕ} (a : Fin r → ℝ) (ha : ∀ u, 0 < a u) :
    ∑ τ : Equiv.Perm (Fin r), ∏ u : Fin r, (1 / (∑ v : Fin r with u ≤ v, a (τ v))) =
      ∏ u : Fin r, (1 / a u) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let S : ℝ := ∑ u : Fin (r + 1), a u
    have hSpos : 0 < S := Finset.sum_pos (fun u _ => ha u) Finset.univ_nonempty
    have hfactor : ∀ τ : Equiv.Perm (Fin (r + 1)),
        ∏ u : Fin (r + 1), (1 / (∑ v : Fin (r + 1) with u ≤ v, a (τ v))) =
          (1 / S) * ∏ u : Fin r, (1 / (∑ v : Fin r with u ≤ v, a (τ v.succ))) := by
      intro τ
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 1
        have h1 : (Finset.univ.filter fun v : Fin (r + 1) => (0 : Fin (r + 1)) ≤ v) = Finset.univ := by
          ext v; simp
        rw [h1]
        exact Equiv.sum_comp τ a
      · refine Finset.prod_congr rfl fun u _ => ?_
        congr 1
        have h1 : (Finset.univ.filter fun v : Fin (r + 1) => u.succ ≤ v) =
            (Finset.univ.filter fun w : Fin r => u ≤ w).image Fin.succ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hv
            have hv0 : v ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.succ_pos u) hv)
            refine ⟨v.pred hv0, ?_, Fin.succ_pred v hv0⟩
            rw [← Fin.succ_le_succ_iff, Fin.succ_pred]
            exact hv
          · rintro ⟨w, hw, rfl⟩
            exact Fin.succ_le_succ_iff.mpr hw
        rw [h1, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    simp_rw [hfactor, ← Finset.mul_sum]
    let hdecomp := Equiv.Perm.decomposeFin (n := r)
    rw [← Equiv.sum_comp hdecomp.symm]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin (r + 1),
        ∑ σ : Equiv.Perm (Fin r),
          ∏ u : Fin r, (1 / (∑ v : Fin r with u ≤ v, a ((hdecomp.symm (x, σ)) v.succ))) =
        a x * ∏ y : Fin (r + 1), (1 / a y) := by
      intro x
      have hsucc_eq : ∀ (σ : Equiv.Perm (Fin r)) (v : Fin r),
          (hdecomp.symm (x, σ)) v.succ = (Equiv.swap 0 x) (σ v).succ := by
        intro σ v
        exact Equiv.Perm.decomposeFin_symm_apply_succ σ x v
      simp_rw [hsucc_eq]
      rw [ih (fun w : Fin r => a ((Equiv.swap 0 x) w.succ)) (fun w => ha _)]
      have hprod_split : ∏ y : Fin (r + 1), (1 / a y) =
          (1 / a x) * ∏ w : Fin r, (1 / a ((Equiv.swap 0 x) w.succ)) := by
        rw [← Equiv.prod_comp (Equiv.swap (0 : Fin (r + 1)) x) (fun y => 1 / a y), Fin.prod_univ_succ]
        simp
      rw [hprod_split]
      have hax : a x ≠ 0 := (ha x).ne'
      field_simp [hax]
    simp_rw [hinner, ← Finset.sum_mul]
    have hS_ne : S ≠ 0 := hSpos.ne'
    have hS_eq : ∑ x : Fin (r + 1), a x = S := rfl
    rw [hS_eq]
    field_simp [hS_ne]

def pb_gapsToStrict (r : ℕ) (g : Fin r → ℕ) (u : Fin r) : ℕ :=
  (∑ v : Fin r with v ≤ u, g v) + u.val

lemma pb_gapsToStrict_strictMono (r : ℕ) (g : Fin r → ℕ) :
    StrictMono (pb_gapsToStrict r g) := by
  intro u v huv
  unfold pb_gapsToStrict
  have hsub : (Finset.univ.filter fun w : Fin r => w ≤ u) ⊆
      (Finset.univ.filter fun w : Fin r => w ≤ v) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact le_trans hw huv.le
  have hsum_le : ∑ w : Fin r with w ≤ u, g w ≤ ∑ w : Fin r with w ≤ v, g w :=
    Finset.sum_le_sum_of_subset hsub
  have huv_nat : u.val < v.val := huv
  omega

def pb_strictToGaps (r : ℕ) (ι : {ι : Fin r → ℕ // StrictMono ι}) (u : Fin r) : ℕ :=
  if h : u.val = 0 then ι.1 u else ι.1 u - ι.1 ⟨u.val - 1, by omega⟩ - 1

def pb_gapsEquiv (r : ℕ) : (Fin r → ℕ) ≃ {ι : Fin r → ℕ // StrictMono ι} where
  toFun g := ⟨pb_gapsToStrict r g, pb_gapsToStrict_strictMono r g⟩
  invFun ι := pb_strictToGaps r ι
  left_inv g := by
    funext u
    unfold pb_strictToGaps pb_gapsToStrict
    dsimp only
    split_ifs with hu
    · have hfil : (Finset.univ.filter fun v : Fin r => v ≤ u) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff]
        omega
      simp [hfil, hu]
    · let up : Fin r := ⟨u.val - 1, by omega⟩
      have hfil : (Finset.univ.filter fun v : Fin r => v ≤ u) =
          insert u (Finset.univ.filter fun v : Fin r => v ≤ up) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff, up]
        omega
      have hnotmem : u ∉ Finset.univ.filter fun v : Fin r => v ≤ up := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, up]
        omega
      rw [hfil, Finset.sum_insert hnotmem]
      dsimp only [up]
      omega
  right_inv ι := by
    ext u
    dsimp only [pb_gapsToStrict]
    suffices ∀ (k : ℕ) (hk : k < r),
        (∑ v : Fin r with v ≤ ⟨k, hk⟩, pb_strictToGaps r ι v) + k = ι.1 ⟨k, hk⟩ by
      exact this u.val u.isLt
    intro k
    induction k with
    | zero =>
      intro hk
      have hfil : (Finset.univ.filter fun v : Fin r => v ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
        ext v; simp [Fin.le_def, Fin.ext_iff]
      simp [hfil, pb_strictToGaps]
    | succ k ih =>
      intro hk
      have hk' : k < r := by omega
      have hfil : (Finset.univ.filter fun v : Fin r => v ≤ ⟨k + 1, hk⟩) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter fun v : Fin r => v ≤ ⟨k, hk'⟩) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨k + 1, hk⟩ : Fin r) ∉ Finset.univ.filter fun v : Fin r => v ≤ ⟨k, hk'⟩ := by
        simp [Fin.le_def]
      rw [hfil, Finset.sum_insert hnotmem]
      have hprev := ih hk'
      have hlt : ι.1 ⟨k, hk'⟩ < ι.1 ⟨k + 1, hk⟩ := ι.2 (by show k < k + 1; omega)
      have hgap : pb_strictToGaps r ι ⟨k + 1, hk⟩ = ι.1 ⟨k + 1, hk⟩ - ι.1 ⟨k, hk'⟩ - 1 := by
        simp [pb_strictToGaps]
      rw [hgap]
      omega

lemma pb_tsum_pi_prod {r : ℕ} (f : Fin r → ℕ → ℝ)
    (hnn : ∀ u k, 0 ≤ f u k) (hsum : ∀ u, Summable (f u)) :
    Summable (fun g : Fin r → ℕ => ∏ u : Fin r, f u (g u)) ∧
    ∑' g : Fin r → ℕ, ∏ u : Fin r, f u (g u) = ∏ u : Fin r, ∑' k : ℕ, f u k := by
  induction r with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · rw [tsum_fintype]; simp
  | succ r ih =>
    let e : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) :=
      { toFun := fun g => (g 0, fun u => g u.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, b⟩ => by simp }
    have hih := ih (fun u => f u.succ) (fun u => hnn u.succ) (fun u => hsum u.succ)
    have hprod_sum : Summable (fun p : ℕ × (Fin r → ℕ) => f 0 p.1 * ∏ u : Fin r, f u.succ (p.2 u)) := by
      rw [summable_prod_of_nonneg (f := fun p : ℕ × (Fin r → ℕ) => f 0 p.1 * ∏ u : Fin r, f u.succ (p.2 u))
        (fun p => mul_nonneg (hnn 0 p.1) (Finset.prod_nonneg fun u _ => hnn u.succ (p.2 u)))]
      refine ⟨fun k => hih.1.mul_left (f 0 k), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hsum 0).mul_right _
    have hcomp : (fun g : Fin (r + 1) → ℕ => ∏ u : Fin (r + 1), f u (g u)) =
        (fun p : ℕ × (Fin r → ℕ) => f 0 p.1 * ∏ u : Fin r, f u.succ (p.2 u)) ∘ e := by
      funext g
      simp [e, Fin.prod_univ_succ]
    constructor
    · rw [hcomp]
      exact hprod_sum.comp_injective e.injective
    · have htsum_eq : ∑' g : Fin (r + 1) → ℕ, ∏ u : Fin (r + 1), f u (g u) =
          ∑' p : ℕ × (Fin r → ℕ), f 0 p.1 * ∏ u : Fin r, f u.succ (p.2 u) := by
        rw [← e.tsum_eq (fun p : ℕ × (Fin r → ℕ) => f 0 p.1 * ∏ u : Fin r, f u.succ (p.2 u))]
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ]
      rw [htsum_eq, ← (hsum 0).tsum_mul_tsum hih.1 hprod_sum, hih.2, Fin.prod_univ_succ]

lemma pb_tsum_prod_fintype {α β : Type*} [Fintype α] {f : α × β → ℝ}
    (hf : ∀ a, Summable (fun b => f (a, b))) :
    Summable f ∧ ∑' p : α × β, f p = ∑ a : α, ∑' b : β, f (a, b) := by
  have hpiece : ∀ a : α, HasSum (fun p : α × β => if p.1 = a then f (a, p.2) else 0) (∑' b : β, f (a, b)) := by
    intro a
    have h1 : HasSum (fun b : β => f (a, b)) (∑' b : β, f (a, b)) := (hf a).hasSum
    have hinj : Function.Injective (fun b : β => (a, b)) := fun b₁ b₂ h => (Prod.mk.inj h).2
    rw [← hinj.hasSum_iff]
    · convert h1 using 1
      funext b
      simp
    · intro p hp
      have hne : p.1 ≠ a := by
        intro heq
        exact hp ⟨p.2, Prod.ext heq.symm rfl⟩
      simp [hne]
  have hsum_all : HasSum (fun p : α × β => ∑ a : α, if p.1 = a then f (a, p.2) else 0)
      (∑ a : α, ∑' b : β, f (a, b)) := hasSum_sum fun a _ => hpiece a
  have hfun : (fun p : α × β => ∑ a : α, if p.1 = a then f (a, p.2) else 0) = f := by
    funext ⟨a, b⟩
    simp
  rw [hfun] at hsum_all
  exact ⟨hsum_all.summable, hsum_all.tsum_eq⟩

lemma pb_integral_strict_gemW
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    {r : ℕ} (a : Fin r → ℕ) (g : Fin r → ℕ) :
    ∫ θ, (∏ u : Fin r, (pb_gemW U θ (pb_gapsToStrict r g u)) ^ (a u)) ∂ν =
      ∏ u : Fin r,
        ((1 / ((pb_suffixSum a u : ℝ) + 1)) ^ (g u) *
          (((a u).factorial : ℝ) * ((pb_strictSuffixSum a u).factorial : ℝ) /
            ((pb_suffixSum a u + 1).factorial : ℝ))) := by
  let ι : Fin r → ℕ := pb_gapsToStrict r g
  have hι_mono : StrictMono ι := pb_gapsToStrict_strictMono r g
  let N : ℕ := (∑ v : Fin r, g v) + r
  have hι_lt : ∀ u : Fin r, ι u < N := by
    intro u
    change (∑ v : Fin r with v ≤ u, g v) + u.val < (∑ v : Fin r, g v) + r
    have h1 : ∑ v : Fin r with v ≤ u, g v ≤ ∑ v : Fin r, g v :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : u.val < r := u.isLt
    omega
  let e1 : Fin N → ℕ := fun j => ∑ u : Fin r, if ι u = j.val then a u else 0
  let e2 : Fin N → ℕ := fun j => ∑ u : Fin r, if j.val < ι u then a u else 0
  have hrewrite : ∀ θ,
      ∏ u : Fin r, (pb_gemW U θ (pb_gapsToStrict r g u)) ^ (a u) =
        ∏ j : Fin N, (U θ j.val) ^ (e1 j) * (1 - U θ j.val) ^ (e2 j) := by
    intro θ
    change ∏ u : Fin r, (pb_gemW U θ (ι u)) ^ (a u) = _
    have hstep1 : ∏ u : Fin r, (pb_gemW U θ (ι u)) ^ (a u) =
        (∏ u : Fin r, (U θ (ι u)) ^ (a u)) *
          ∏ u : Fin r, ∏ j ∈ Finset.range (ι u), (1 - U θ j) ^ (a u) := by
      simp_rw [pb_gemW, mul_pow, Finset.prod_pow, Finset.prod_mul_distrib]
    rw [hstep1, Finset.prod_mul_distrib]
    congr 1
    · have h1 : ∀ j : Fin N,
          (U θ j.val) ^ (e1 j) = ∏ u : Fin r, (U θ j.val) ^ (if ι u = j.val then a u else 0) := by
        intro j; rw [Finset.prod_pow_eq_pow_sum]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hmem : (⟨ι u, hι_lt u⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.prod_eq_single ⟨ι u, hι_lt u⟩]
      · simp
      · intro j _ hne
        have hne' : ι u ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd hmem h
    · have h2 : ∀ j : Fin N,
          (1 - U θ j.val) ^ (e2 j) = ∏ u : Fin r, (1 - U θ j.val) ^ (if j.val < ι u then a u else 0) := by
        intro j; rw [Finset.prod_pow_eq_pow_sum]
      simp_rw [h2]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← Fin.prod_univ_eq_prod_range (fun j => (1 - U θ j) ^ (a u)) (ι u)]
      have hsub : ∏ j : Fin N, (1 - U θ j.val) ^ (if j.val < ι u then a u else 0) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < ι u), (1 - U θ j.val) ^ (a u) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => j.val < ι u)]
        have h1 : ∏ x ∈ Finset.univ.filter (fun j : Fin N => j.val < ι u),
            (1 - U θ x.val) ^ (if x.val < ι u then a u else 0) =
            ∏ x ∈ Finset.univ.filter (fun j : Fin N => j.val < ι u), (1 - U θ x.val) ^ (a u) := by
          refine Finset.prod_congr rfl fun x hx => ?_
          simp [(Finset.mem_filter.mp hx).2]
        have h2' : ∏ x ∈ Finset.univ.filter (fun j : Fin N => ¬ j.val < ι u),
            (1 - U θ x.val) ^ (if x.val < ι u then a u else 0) = 1 := by
          refine Finset.prod_eq_one fun x hx => ?_
          have hnot : ¬ x.val < ι u := (Finset.mem_filter.mp hx).2
          rw [if_neg hnot, pow_zero]
        rw [h1, h2', mul_one]
      rw [hsub]
      refine Finset.prod_nbij (fun k : Fin (ι u) => ⟨k.val, lt_trans k.isLt (hι_lt u)⟩) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hjlt : j.val < ι u := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        exact ⟨⟨j.val, hjlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro k _; rfl
  simp_rw [hrewrite]
  rw [pb_integral_prod_U ν U hU hU01 hUcdf N
    (fun j u => u ^ (e1 j) * (1 - u) ^ (e2 j))
    (fun j => by fun_prop)]
  simp_rw [pb_beta_integral]
  -- Partition Fin N into blocks B u = {j | (∀ w < u, ι w < j.val) ∧ j.val ≤ ι u}
  let B : Fin r → Finset (Fin N) := fun u =>
    Finset.univ.filter fun j : Fin N => j.val ≤ ι u ∧ ∀ w : Fin r, w < u → ι w < j.val
  have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) B := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (h2.2 u₁ hlt) (not_lt.mpr h1.1)
    · exact absurd (h1.2 u₂ hgt) (not_lt.mpr h2.1)
  have hB_cover : Finset.univ.biUnion B = (Finset.univ : Finset (Fin N)) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, B, Finset.mem_filter]
    have hnonempty : (Finset.univ.filter fun u : Fin r => j.val ≤ ι u).Nonempty := by
      have hr_pos : 0 < r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this
        have hN0 : N = 0 := by simp [N]
        have := j.isLt
        omega
      refine ⟨⟨r - 1, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : ι ⟨r - 1, by omega⟩ = N - 1 := by
        simp only [ι, pb_gapsToStrict, N]
        have hfil : (Finset.univ.filter fun v : Fin r => v ≤ ⟨r - 1, by omega⟩) = Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
          have := v.isLt; omega
        rw [hfil]; omega
      have := j.isLt
      omega
    let u0 := (Finset.univ.filter fun u : Fin r => j.val ≤ ι u).min' hnonempty
    refine ⟨u0, (Finset.mem_filter.mp (Finset.min'_mem _ hnonempty)).2, fun w hw => ?_⟩
    by_contra hle
    push_neg at hle
    have hw_mem : w ∈ Finset.univ.filter fun u : Fin r => j.val ≤ ι u := by simp [hle]
    exact absurd (Finset.min'_le _ w hw_mem) (not_le.mpr hw)
  rw [← hB_cover, Finset.prod_biUnion hB_disj]
  refine Finset.prod_congr rfl fun u _ => ?_
  let j_end : Fin N := ⟨ι u, hι_lt u⟩
  have hj_end_mem : j_end ∈ B u := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, j_end]
    exact ⟨le_refl _, fun w hw => hι_mono hw⟩
  rw [← Finset.mul_prod_erase (B u) _ hj_end_mem, mul_comm]
  congr 1
  · -- Remaining elements in (B u).erase j_end: exact card g u, each has e1 = 0, e2 = pb_suffixSum a u
    have hval_gap : ∀ j ∈ (B u).erase j_end,
        ((e1 j).factorial : ℝ) * ((e2 j).factorial : ℝ) / ((e1 j + e2 j + 1).factorial : ℝ) =
          1 / ((pb_suffixSum a u : ℝ) + 1) := by
      intro j hj
      have hj_ne : j ≠ j_end := (Finset.mem_erase.mp hj).1
      have hj_B := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hj_lt : j.val < ι u := lt_of_le_of_ne hj_B.1 fun h => hj_ne (Fin.ext h)
      have he1 : e1 j = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with hv
        · exfalso
          rcases lt_trichotomy v u with hlt | rfl | hgt
          · have := hj_B.2 v hlt; omega
          · omega
          · have := hι_mono hgt; omega
        · rfl
      have he2 : e2 j = pb_suffixSum a u := by
        unfold e2 pb_suffixSum
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hiff : j.val < ι v ↔ u ≤ v := by
          constructor
          · intro hlt
            by_contra hnu
            have hvu : v < u := lt_of_not_ge hnu
            have := hj_B.2 v hvu
            omega
          · intro huv
            exact lt_of_lt_of_le hj_lt (hι_mono.monotone huv)
        simp [hiff]
      rw [he1, he2, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.factorial_succ]
      push_cast
      have hf : ((pb_suffixSum a u).factorial : ℝ) ≠ 0 := by positivity
      have hs : ((pb_suffixSum a u : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hf, hs]
    rw [Finset.prod_congr rfl hval_gap, Finset.prod_const]
    congr 1
    -- Show ((B u).erase j_end).card = g u
    let base : ℕ := if h : u.val = 0 then 0 else ι ⟨u.val - 1, by omega⟩ + 1
    have hbase_le : base + g u = ι u := by
      simp only [base, ι, pb_gapsToStrict]
      split_ifs with hu
      · have hfil : (Finset.univ.filter fun v : Fin r => v ≤ u) = {u} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
            Fin.ext_iff]
          omega
        simp [hfil, hu]
      · let up : Fin r := ⟨u.val - 1, by omega⟩
        have hfil : (Finset.univ.filter fun v : Fin r => v ≤ u) =
            insert u (Finset.univ.filter fun v : Fin r => v ≤ up) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
            Fin.ext_iff, up]
          omega
        have hnotmem : u ∉ Finset.univ.filter fun v : Fin r => v ≤ up := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, up]
          omega
        rw [hfil, Finset.sum_insert hnotmem]
        dsimp only [up]
        omega
    have hcard_eq : ((B u).erase j_end).card = (Finset.Ico base (ι u)).card := by
      refine Finset.card_nbij (fun j : Fin N => j.val) ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_coe.mp hj
        have hj_ne : j ≠ j_end := (Finset.mem_erase.mp hj').1
        have hj_B := (Finset.mem_filter.mp (Finset.mem_erase.mp hj').2).2
        have hj_lt : j.val < ι u := lt_of_le_of_ne hj_B.1 fun h => hj_ne (Fin.ext h)
        refine Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨?_, hj_lt⟩)
        simp only [base]
        split_ifs with hu
        · exact Nat.zero_le _
        · have hlt : (⟨u.val - 1, by omega⟩ : Fin r) < u := by show u.val - 1 < u.val; omega
          have := hj_B.2 ⟨u.val - 1, by omega⟩ hlt
          omega
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        have hk' := Finset.mem_Ico.mp (Finset.mem_coe.mp hk)
        refine ⟨⟨k, lt_trans hk'.2 (hι_lt u)⟩, Finset.mem_coe.mpr ?_, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨fun h => by have := Fin.mk.inj h; omega, ?_⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hk'.2.le, fun w hw => ?_⟩
        have hu0 : u.val ≠ 0 := by
          intro h0; have : w.val < u.val := hw; omega
        have hbase_eq : base = ι ⟨u.val - 1, by omega⟩ + 1 := by simp [base, hu0]
        have hwle : w ≤ ⟨u.val - 1, by omega⟩ := by
          show w.val ≤ u.val - 1
          have : w.val < u.val := hw
          omega
        have := hι_mono.monotone hwle
        omega
    rw [hcard_eq, Nat.card_Ico]
    omega
  · -- Endpoint j_end = ι u: e1 = a u, e2 = pb_strictSuffixSum a u
    have he1 : e1 j_end = a u := by
      unfold e1
      rw [Finset.sum_eq_single u]
      · simp [j_end]
      · intro v _ hne
        have : ι v ≠ ι u := fun h => hne (hι_mono.injective h)
        simp [j_end, this]
      · intro h; exact absurd (Finset.mem_univ u) h
    have he2 : e2 j_end = pb_strictSuffixSum a u := by
      unfold e2 pb_strictSuffixSum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [j_end, hι_mono.lt_iff_lt]
    rw [he1, he2, ← pb_suffixSum_eq_add]

lemma pb_tsum_strict_gemW
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    {r : ℕ} (a : Fin r → ℕ) (ha : ∀ u, 1 ≤ a u) :
    Summable (fun ι : {ι : Fin r → ℕ // StrictMono ι} =>
      ∫ θ, (∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) ∂ν) ∧
    ∑' ι : {ι : Fin r → ℕ // StrictMono ι},
      ∫ θ, (∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) ∂ν =
      (∏ u : Fin r, ((a u).factorial : ℝ) / (pb_suffixSum a u : ℝ)) /
        ((∑ u : Fin r, a u).factorial : ℝ) := by
  let e := pb_gapsEquiv r
  let C : Fin r → ℝ := fun u =>
    ((a u).factorial : ℝ) * ((pb_strictSuffixSum a u).factorial : ℝ) /
      ((pb_suffixSum a u + 1).factorial : ℝ)
  let q : Fin r → ℝ := fun u => 1 / ((pb_suffixSum a u : ℝ) + 1)
  have hq_nn : ∀ u, 0 ≤ q u := fun u => by positivity
  have hq_lt1 : ∀ u, q u < 1 := fun u => by
    simp only [q]
    rw [div_lt_one (by positivity)]
    have := pb_suffixSum_pos a ha u
    have : (1 : ℝ) ≤ (pb_suffixSum a u : ℝ) := by exact_mod_cast this
    linarith
  have hC_nn : ∀ u, 0 ≤ C u := fun u => by positivity
  have hf_sum : ∀ u, Summable (fun k : ℕ => (q u) ^ k * C u) := fun u =>
    (summable_geometric_of_lt_one (hq_nn u) (hq_lt1 u)).mul_right (C u)
  have hpi := pb_tsum_pi_prod (fun u k => (q u) ^ k * C u)
    (fun u k => mul_nonneg (pow_nonneg (hq_nn u) k) (hC_nn u)) hf_sum
  have hcomp : (fun g : Fin r → ℕ =>
      ∫ θ, (∏ u : Fin r, (pb_gemW U θ ((e g).1 u)) ^ (a u)) ∂ν) =
      fun g : Fin r → ℕ => ∏ u : Fin r, (q u) ^ (g u) * C u := by
    funext g
    exact pb_integral_strict_gemW ν U hU hU01 hUcdf a g
  constructor
  · have h1 : Summable (fun g : Fin r → ℕ =>
        ∫ θ, (∏ u : Fin r, (pb_gemW U θ ((e g).1 u)) ^ (a u)) ∂ν) := by
      rw [hcomp]; exact hpi.1
    exact (e.summable_iff).mp h1
  · rw [← e.tsum_eq, hcomp, hpi.2]
    have hgeom : ∀ u : Fin r,
        ∑' k : ℕ, (q u) ^ k * C u =
          (((a u).factorial : ℝ) / (pb_suffixSum a u : ℝ)) *
            (((pb_strictSuffixSum a u).factorial : ℝ) / ((pb_suffixSum a u).factorial : ℝ)) := by
      intro u
      rw [tsum_mul_right, tsum_geometric_of_lt_one (hq_nn u) (hq_lt1 u)]
      simp only [q, C]
      rw [Nat.factorial_succ (pb_suffixSum a u)]
      push_cast
      have hb : (pb_suffixSum a u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pb_suffixSum_pos a ha u).ne'
      have hb1 : (pb_suffixSum a u : ℝ) + 1 ≠ 0 := by positivity
      have hbf : ((pb_suffixSum a u).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hb, hb1, hbf]
      ring
    simp_rw [hgeom, Finset.prod_mul_distrib, pb_prod_suffix_telescope]
    ring

def pb_injToPermStrict (r : ℕ) :
    {ι : Fin r → ℕ // Function.Injective ι} ≃
      Equiv.Perm (Fin r) × {ι : Fin r → ℕ // StrictMono ι} := by
  refine
    { toFun := fun ⟨ι, hι⟩ =>
        let S : Finset ℕ := Finset.univ.image ι
        have hcard : S.card = r := by
          rw [Finset.card_image_of_injective _ hι, Finset.card_fin]
        let emb : Fin r ↪o ℕ := S.orderEmbOfFin hcard
        have himg : ∀ u : Fin r, ι u ∈ Set.range emb := by
          intro u
          have hm : ι u ∈ (S : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem ι (Finset.mem_univ u))
          rw [← Finset.range_orderEmbOfFin S hcard] at hm
          exact hm
        let f : Fin r → Fin r := fun u => Classical.choose (himg u)
        have hf : ∀ u, emb (f u) = ι u := fun u => Classical.choose_spec (himg u)
        have hf_inj : Function.Injective f := by
          intro u₁ u₂ h
          exact hι (by rw [← hf u₁, ← hf u₂, h])
        (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ⟨emb, emb.strictMono⟩)
      invFun := fun ⟨τ, ⟨emb, hemb⟩⟩ =>
        ⟨emb ∘ τ, hemb.injective.comp τ.injective⟩
      left_inv := fun ⟨ι, hι⟩ => by
        ext u
        dsimp only [Function.comp_apply]
        exact Classical.choose_spec (show ι u ∈ Set.range ((Finset.univ.image ι).orderEmbOfFin _) from by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem ι (Finset.mem_univ u)))
      right_inv := fun ⟨τ, ⟨emb, hemb⟩⟩ => by
        have hS : Finset.univ.image (emb ∘ τ) = Finset.univ.image emb := by
          ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨u, hu⟩ => ⟨τ u, hu⟩, fun ⟨v, hv⟩ => ⟨τ.symm v, by simpa using hv⟩⟩
        have hcard : (Finset.univ.image (emb ∘ τ)).card = r := by
          rw [Finset.card_image_of_injective _ (hemb.injective.comp τ.injective), Finset.card_fin]
        have hemb_fn : ∀ v : Fin r,
            ((Finset.univ.image (emb ∘ τ)).orderEmbOfFin hcard) v = emb v := by
          have h1 := Finset.orderEmbOfFin_unique' (s := Finset.univ.image (emb ∘ τ)) hcard
            (f := OrderEmbedding.ofStrictMono emb hemb)
            (fun u => by rw [hS]; exact Finset.mem_image_of_mem emb (Finset.mem_univ u))
          intro v
          exact (congrFun (congrArg DFunLike.coe h1) v).symm
        have h2 : (⟨(Finset.univ.image (emb ∘ τ)).orderEmbOfFin hcard,
            ((Finset.univ.image (emb ∘ τ)).orderEmbOfFin hcard).strictMono⟩ :
            {ι : Fin r → ℕ // StrictMono ι}) = ⟨emb, hemb⟩ := by
          ext u
          exact hemb_fn u
        refine Prod.ext ?_ h2
        ext u
        dsimp only [Equiv.ofBijective_apply]
        have hmem : (emb ∘ τ) u ∈ Set.range ((Finset.univ.image (emb ∘ τ)).orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        have hval := Classical.choose_spec hmem
        rw [hemb_fn] at hval
        exact congrArg Fin.val (hemb.injective hval) }

lemma pb_integral_inj_gemW
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    {r : ℕ} (a : Fin r → ℕ) (ha : ∀ u, 1 ≤ a u) :
    ∫ θ, (∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
        ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) ∂ν =
      (∏ u : Fin r, ((a u - 1).factorial : ℝ)) / ((∑ u : Fin r, a u).factorial : ℝ) := by
  have hmeas_W : ∀ i, Measurable (fun θ => pb_gemW U θ i) := fun i =>
    ((measurable_pi_apply i).comp hU).mul
      (Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j).comp hU))
  have hterm_nn : ∀ (ι : {ι : Fin r → ℕ // Function.Injective ι}) (θ : Θ),
      0 ≤ ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u) := fun ι θ =>
    Finset.prod_nonneg fun u _ => pow_nonneg (pb_gemW_pos U hU01 θ _).le _
  have hterm_le1 : ∀ (ι : {ι : Fin r → ℕ // Function.Injective ι}) (θ : Θ),
      ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u) ≤ 1 := fun ι θ => by
    refine Finset.prod_le_one₀ (fun u _ => pow_nonneg (pb_gemW_pos U hU01 θ _).le _) fun u _ => ?_
    refine pow_le_one₀ (pb_gemW_pos U hU01 θ _).le ?_
    calc pb_gemW U θ (ι.1 u) ≤ ∑' i, pb_gemW U θ i :=
          (pb_gemW_summable U hU01 θ).le_tsum (ι.1 u) (fun i _ => (pb_gemW_pos U hU01 θ i).le)
      _ ≤ 1 := pb_gemW_tsum_le_one U hU01 θ
  have hterm_int : ∀ ι : {ι : Fin r → ℕ // Function.Injective ι},
      MeasureTheory.Integrable (fun θ => ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) ν := fun ι => by
    refine MeasureTheory.Integrable.of_bound
      (Finset.measurable_prod _ fun u _ => (hmeas_W (ι.1 u)).pow_const (a u)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn ι θ)]
    exact hterm_le1 ι θ
  let e := pb_injToPermStrict r
  have hreidx : ∀ (τ : Equiv.Perm (Fin r)) (emb : {ι : Fin r → ℕ // StrictMono ι}) (θ : Θ),
      ∏ u : Fin r, (pb_gemW U θ ((e.symm (τ, emb)).1 u)) ^ (a u) =
        ∏ v : Fin r, (pb_gemW U θ (emb.1 v)) ^ (a (τ.symm v)) := by
    intro τ emb θ
    change ∏ u : Fin r, (pb_gemW U θ (emb.1 (τ u))) ^ (a u) = _
    rw [← Equiv.prod_comp τ.symm]
    simp
  have hpair := pb_tsum_prod_fintype (f := fun p : Equiv.Perm (Fin r) × {ι : Fin r → ℕ // StrictMono ι} =>
      ∫ θ, (∏ u : Fin r, (pb_gemW U θ ((e.symm p).1 u)) ^ (a u)) ∂ν) (fun τ => by
    have h1 := (pb_tsum_strict_gemW ν U hU hU01 hUcdf (fun v => a (τ.symm v)) (fun v => ha _)).1
    simpa only [hreidx] using h1)
  have hsum_int : Summable (fun ι : {ι : Fin r → ℕ // Function.Injective ι} =>
      ∫ θ, ‖∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)‖ ∂ν) := by
    have hnorm : ∀ ι : {ι : Fin r → ℕ // Function.Injective ι},
        (∫ θ, ‖∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)‖ ∂ν) =
        ∫ θ, (∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) ∂ν := fun ι =>
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn ι θ)])
    simp_rw [hnorm]
    exact (e.symm.summable_iff).mp hpair.1
  have hcomm := (MeasureTheory.hasSum_integral_of_summable_integral_norm hterm_int hsum_int).tsum_eq.symm
  rw [hcomm, ← e.symm.tsum_eq, hpair.2]
  have hinner : ∀ τ : Equiv.Perm (Fin r),
      ∑' emb : {ι : Fin r → ℕ // StrictMono ι},
        ∫ θ, (∏ u : Fin r, (pb_gemW U θ ((e.symm (τ, emb)).1 u)) ^ (a u)) ∂ν =
      ((∏ u : Fin r, ((a u).factorial : ℝ)) / ((∑ u : Fin r, a u).factorial : ℝ)) *
        ∏ u : Fin r, (1 / (∑ v : Fin r with u ≤ v, (a (τ.symm v) : ℝ))) := by
    intro τ
    simp_rw [hreidx]
    rw [(pb_tsum_strict_gemW ν U hU hU01 hUcdf (fun v => a (τ.symm v)) (fun v => ha _)).2]
    have hsum_eq : ∑ v : Fin r, a (τ.symm v) = ∑ u : Fin r, a u := Equiv.sum_comp τ.symm a
    have hprod_eq : ∏ v : Fin r, ((a (τ.symm v)).factorial : ℝ) = ∏ u : Fin r, ((a u).factorial : ℝ) :=
      Equiv.prod_comp τ.symm (fun u => ((a u).factorial : ℝ))
    rw [hsum_eq]
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, hprod_eq]
    unfold pb_suffixSum
    simp only [Nat.cast_sum, Finset.prod_const_one, mul_one]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  have hinv_sum : ∑ τ : Equiv.Perm (Fin r),
      ∏ u : Fin r, (1 / (∑ v : Fin r with u ≤ v, (a (τ.symm v) : ℝ))) =
      ∏ u : Fin r, (1 / (a u : ℝ)) := by
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
    simp only [Equiv.inv_apply]
    exact pb_perm_suffix_inv_sum (fun u => (a u : ℝ)) (fun u => by exact_mod_cast ha u)
  rw [hinv_sum]
  rw [div_mul_eq_mul_div, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  have hau : 1 ≤ a u := ha u
  have hfac : (a u).factorial = a u * (a u - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hau]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hau]
  rw [hfac, Nat.cast_mul]
  have hne : (a u : ℝ) ≠ 0 := by exact_mod_cast (by omega : a u ≠ 0)
  field_simp [hne]

/-! ### Section 4: Power-sum monomials, surjection expansion, and S_n moment convergence -/

def pb_psum (d : ℕ) (x : YSeq) : ℝ :=
  ∑' i : ℕ, (x i) ^ d

def pb_mono (l : List ℕ) (x : YSeq) : ℝ :=
  ∏ s : Fin l.length, pb_psum (l[s] + 1) x

def pb_snP {n : ℕ} (d : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x : Fin n, ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ)

def pb_snMono {n : ℕ} (l : List ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ s : Fin l.length, pb_snP (l[s] + 1) σ

lemma pb_tsum_pi_prod_gen {α : Type*} {k : ℕ} (f : Fin k → α → ℝ)
    (hnn : ∀ s x, 0 ≤ f s x) (hsum : ∀ s, Summable (f s)) :
    Summable (fun g : Fin k → α => ∏ s : Fin k, f s (g s)) ∧
    ∑' g : Fin k → α, ∏ s : Fin k, f s (g s) = ∏ s : Fin k, ∑' x : α, f s x := by
  induction k with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · rw [tsum_fintype]; simp
  | succ k ih =>
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun g => (g 0, fun u => g u.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, b⟩ => by simp }
    have hih := ih (fun u => f u.succ) (fun u => hnn u.succ) (fun u => hsum u.succ)
    have hprod_sum : Summable (fun p : α × (Fin k → α) => f 0 p.1 * ∏ u : Fin k, f u.succ (p.2 u)) := by
      rw [summable_prod_of_nonneg (f := fun p : α × (Fin k → α) => f 0 p.1 * ∏ u : Fin k, f u.succ (p.2 u))
        (fun p => mul_nonneg (hnn 0 p.1) (Finset.prod_nonneg fun u _ => hnn u.succ (p.2 u)))]
      refine ⟨fun x => hih.1.mul_left (f 0 x), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hsum 0).mul_right _
    have hcomp : (fun g : Fin (k + 1) → α => ∏ u : Fin (k + 1), f u (g u)) =
        (fun p : α × (Fin k → α) => f 0 p.1 * ∏ u : Fin k, f u.succ (p.2 u)) ∘ e := by
      funext g
      simp [e, Fin.prod_univ_succ]
    constructor
    · rw [hcomp]
      exact hprod_sum.comp_injective e.injective
    · have htsum_eq : ∑' g : Fin (k + 1) → α, ∏ u : Fin (k + 1), f u (g u) =
          ∑' p : α × (Fin k → α), f 0 p.1 * ∏ u : Fin k, f u.succ (p.2 u) := by
        rw [← e.tsum_eq (fun p : α × (Fin k → α) => f 0 p.1 * ∏ u : Fin k, f u.succ (p.2 u))]
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ]
      rw [htsum_eq, ← (hsum 0).tsum_mul_tsum hih.1 hprod_sum, hih.2, Fin.prod_univ_succ]

def pb_surjInjEquiv (α : Type*) (k r : ℕ) :
    ({π : Fin k → Fin r // Function.Surjective π} × {ι : Fin r → α // Function.Injective ι}) ≃
      ({f : Fin k → α // (Finset.univ.image f).card = r} × Equiv.Perm (Fin r)) :=
  let F_r := {f : Fin k → α // (Finset.univ.image f).card = r}
  let e0 : ∀ f : F_r, Fin r ≃ (Finset.univ.image f.1) := fun f =>
    Classical.choice ⟨Fintype.equivOfCardEq (by simp [f.2])⟩
  { toFun := fun ⟨⟨π, hπ⟩, ⟨ι, hι⟩⟩ =>
      have himg : Finset.univ.image (ι ∘ π) = Finset.univ.image ι := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨s, hs⟩ => ⟨π s, hs⟩, fun ⟨u, hu⟩ =>
          let ⟨s, hs⟩ := hπ u; ⟨s, by rw [hs, hu]⟩⟩
      have hcard : (Finset.univ.image (ι ∘ π)).card = r := by
        rw [himg, Finset.card_image_of_injective _ hι, Finset.card_fin]
      let f : F_r := ⟨ι ∘ π, hcard⟩
      let g : Fin r → Fin r := fun u =>
        (e0 f).symm ⟨ι u, by
          rw [himg]; exact Finset.mem_image_of_mem ι (Finset.mem_univ u)⟩
      have hg_inj : Function.Injective g := by
        intro u₁ u₂ h
        have h1 := congrArg (fun x => ((e0 f) x).1) h
        simp only [g, Equiv.apply_symm_apply] at h1
        exact hι h1
      (f, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj))
    invFun := fun ⟨f, τ⟩ =>
      let ι : Fin r → α := fun u => ((e0 f) (τ u)).1
      let π : Fin k → Fin r := fun s =>
        τ.symm ((e0 f).symm ⟨f.1 s, Finset.mem_image_of_mem f.1 (Finset.mem_univ s)⟩)
      have hι_inj : Function.Injective ι := by
        intro u₁ u₂ h
        exact τ.injective ((e0 f).injective (Subtype.ext h))
      have hπ_surj : Function.Surjective π := by
        intro u
        have hm : ((e0 f) (τ u)).1 ∈ Finset.univ.image f.1 := ((e0 f) (τ u)).2
        rcases Finset.mem_image.mp hm with ⟨s, _, hs⟩
        refine ⟨s, ?_⟩
        simp only [π]
        have hsub : (⟨f.1 s, Finset.mem_image_of_mem f.1 (Finset.mem_univ s)⟩ : Finset.univ.image f.1) =
            (e0 f) (τ u) := Subtype.ext hs
        rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      (⟨π, hπ_surj⟩, ⟨ι, hι_inj⟩)
    left_inv := fun ⟨⟨π, hπ⟩, ⟨ι, hι⟩⟩ => by
      have himg : Finset.univ.image (ι ∘ π) = Finset.univ.image ι := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨s, hs⟩ => ⟨π s, hs⟩, fun ⟨u, hu⟩ =>
          let ⟨s, hs⟩ := hπ u; ⟨s, by rw [hs, hu]⟩⟩
      have hcard : (Finset.univ.image (ι ∘ π)).card = r := by
        rw [himg, Finset.card_image_of_injective _ hι, Finset.card_fin]
      let f : F_r := ⟨ι ∘ π, hcard⟩
      refine Prod.ext ?_ ?_
      · apply Subtype.ext; funext s
        dsimp only [Function.comp_apply]
        apply hι
        let g : Fin r → Fin r := fun u =>
          (e0 f).symm ⟨ι u, by rw [himg]; exact Finset.mem_image_of_mem ι (Finset.mem_univ u)⟩
        have hg_inj : Function.Injective g := by
          intro u₁ u₂ h
          have h1 := congrArg (fun x => ((e0 f) x).1) h
          simp only [g, Equiv.apply_symm_apply] at h1
          exact hι h1
        let eg : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        have hstep : ∀ u : Fin r, ((e0 f) (eg u)).1 = ι u := by
          intro u; simp [eg, g, Equiv.ofBijective_apply]
        have hval := hstep (eg.symm ((e0 f).symm ⟨(ι ∘ π) s, Finset.mem_image_of_mem (ι ∘ π) (Finset.mem_univ s)⟩))
        simp only [Equiv.apply_symm_apply] at hval
        exact hval.symm
      · apply Subtype.ext; funext u
        simp [Equiv.ofBijective_apply]
    right_inv := fun ⟨f, τ⟩ => by
      have hcomp : (fun u => ((e0 f) (τ u)).1) ∘ (fun s =>
          τ.symm ((e0 f).symm ⟨f.1 s, Finset.mem_image_of_mem f.1 (Finset.mem_univ s)⟩)) = f.1 := by
        funext s
        simp
      refine Prod.ext (Subtype.ext hcomp) ?_
      apply Equiv.ext; intro u
      dsimp only [Equiv.ofBijective_apply]
      have hcast : ∀ (f₁ f₂ : F_r) (hff : f₁ = f₂) (y : α)
          (hy₁ : y ∈ Finset.univ.image f₁.1) (hy₂ : y ∈ Finset.univ.image f₂.1),
          (e0 f₁).symm ⟨y, hy₁⟩ = (e0 f₂).symm ⟨y, hy₂⟩ := by
        rintro _ _ rfl _ _ _; rfl
      exact (hcast _ f (Subtype.ext hcomp) ((e0 f) (τ u)).1 _ ((e0 f) (τ u)).2).trans
        (Equiv.symm_apply_apply (e0 f) (τ u)) }

lemma pb_surjInjEquiv_fst (α : Type*) (k r : ℕ)
    (p : {π : Fin k → Fin r // Function.Surjective π} × {ι : Fin r → α // Function.Injective ι}) :
    (pb_surjInjEquiv α k r p).1.1 = p.2.1 ∘ p.1.1 := rfl

lemma pb_prod_tsum_surj {α : Type*} {k : ℕ} (d : Fin k → ℕ)
    (w : α → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∀ s, Summable (fun x => (w x) ^ (d s))) :
    (∀ (r : ℕ) (π : {π : Fin k → Fin r // Function.Surjective π}),
      Summable (fun ι : {ι : Fin r → α // Function.Injective ι} =>
        ∏ u : Fin r, (w (ι.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s))) ∧
    ∏ s : Fin k, ∑' x : α, (w x) ^ (d s) =
      ∑ r ∈ Finset.range (k + 1), (1 / (r.factorial : ℝ)) *
        ∑ π : {π : Fin k → Fin r // Function.Surjective π},
          ∑' ι : {ι : Fin r → α // Function.Injective ι},
            ∏ u : Fin r, (w (ι.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s) := by
  have hpi := pb_tsum_pi_prod_gen (fun s x => (w x) ^ (d s)) (fun s x => pow_nonneg (hw_nn x) _) hw_sum
  have hfib_eq : ∀ (r : ℕ) (π : Fin k → Fin r) (ι : Fin r → α),
      ∏ s : Fin k, (w (ι (π s))) ^ (d s) =
        ∏ u : Fin r, (w (ι u)) ^ (∑ s : Fin k with π s = u, d s) := by
    intro r π ι
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin r))) (g := π)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  have hcard_le : ∀ f : Fin k → α, (Finset.univ.image f).card < k + 1 := fun f => by
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f)
    rw [Finset.card_fin] at h1
    omega
  let F_r (r : ℕ) := {f : Fin k → α // (Finset.univ.image f).card = r}
  have hsum_Fr : ∀ r : ℕ,
      Summable (fun f : F_r r => ∏ s : Fin k, (w (f.1 s)) ^ (d s)) := fun r =>
    hpi.1.comp_injective Subtype.val_injective
  have hsum_pair_r : ∀ r : ℕ,
      Summable (fun p : {π : Fin k → Fin r // Function.Surjective π} × {ι : Fin r → α // Function.Injective ι} =>
        ∏ u : Fin r, (w (p.2.1 u)) ^ (∑ s : Fin k with p.1.1 s = u, d s)) ∧
      (∑ π : {π : Fin k → Fin r // Function.Surjective π},
        ∑' ι : {ι : Fin r → α // Function.Injective ι},
          ∏ u : Fin r, (w (ι.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s)) =
        (r.factorial : ℝ) * ∑' f : F_r r, ∏ s : Fin k, (w (f.1 s)) ^ (d s) := by
    intro r
    have hval_eq : ∀ p : {π : Fin k → Fin r // Function.Surjective π} × {ι : Fin r → α // Function.Injective ι},
        ∏ u : Fin r, (w (p.2.1 u)) ^ (∑ s : Fin k with p.1.1 s = u, d s) =
          ∏ s : Fin k, (w ((pb_surjInjEquiv α k r p).1.1 s)) ^ (d s) := by
      intro p
      rw [pb_surjInjEquiv_fst, ← hfib_eq r p.1.1 p.2.1]
      rfl
    have h1 := pb_tsum_prod_fintype (f := fun q : Equiv.Perm (Fin r) × F_r r =>
      ∏ s : Fin k, (w (q.2.1 s)) ^ (d s)) (fun _ => hsum_Fr r)
    have hhs : HasSum (fun q : Equiv.Perm (Fin r) × F_r r => ∏ s : Fin k, (w (q.2.1 s)) ^ (d s))
        ((r.factorial : ℝ) * ∑' f : F_r r, ∏ s : Fin k, (w (f.1 s)) ^ (d s)) := by
      have hh := h1.1.hasSum
      rw [h1.2] at hh
      simpa [Fintype.card_perm, Fintype.card_fin] using hh
    let e_tot := (pb_surjInjEquiv α k r).trans (Equiv.prodComm (F_r r) (Equiv.Perm (Fin r)))
    have hhs2 := (e_tot.hasSum_iff (f := fun q : Equiv.Perm (Fin r) × F_r r =>
      ∏ s : Fin k, (w (q.2.1 s)) ^ (d s))).mpr hhs
    have hhs3 : HasSum (fun p : {π : Fin k → Fin r // Function.Surjective π} × {ι : Fin r → α // Function.Injective ι} =>
        ∏ u : Fin r, (w (p.2.1 u)) ^ (∑ s : Fin k with p.1.1 s = u, d s))
        ((r.factorial : ℝ) * ∑' f : F_r r, ∏ s : Fin k, (w (f.1 s)) ^ (d s)) :=
      hhs2.congr_fun fun p => hval_eq p
    have hsum_lhs := hhs3.summable
    refine ⟨hsum_lhs, ?_⟩
    have hinner_sum : ∀ π : {π : Fin k → Fin r // Function.Surjective π},
        Summable (fun ι : {ι : Fin r → α // Function.Injective ι} =>
          ∏ u : Fin r, (w (ι.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s)) := fun π =>
      hsum_lhs.comp_injective (i := fun ι : {ι : Fin r → α // Function.Injective ι} => (π, ι))
        (fun _ _ h => (Prod.mk.inj h).2)
    have hpiece : ∀ π : {π : Fin k → Fin r // Function.Surjective π},
        HasSum (fun p : {π : Fin k → Fin r // Function.Surjective π} × {ι : Fin r → α // Function.Injective ι} =>
            if p.1 = π then ∏ u : Fin r, (w (p.2.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s) else 0)
          (∑' ι : {ι : Fin r → α // Function.Injective ι},
            ∏ u : Fin r, (w (ι.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s)) := by
      intro π
      have hinj : Function.Injective (fun ι : {ι : Fin r → α // Function.Injective ι} => (π, ι)) :=
        fun _ _ h => (Prod.mk.inj h).2
      rw [← hinj.hasSum_iff]
      · convert (hinner_sum π).hasSum using 1
        funext ι; simp
      · intro p hp
        have hne : p.1 ≠ π := fun heq => hp ⟨p.2, Prod.ext heq.symm rfl⟩
        simp [hne]
    have hsum_all := hasSum_sum fun π (_ : π ∈ Finset.univ) => hpiece π
    have hsum_all' : HasSum
        (fun p : {π : Fin k → Fin r // Function.Surjective π} × {ι : Fin r → α // Function.Injective ι} =>
          ∏ u : Fin r, (w (p.2.1 u)) ^ (∑ s : Fin k with p.1.1 s = u, d s))
        (∑ π : {π : Fin k → Fin r // Function.Surjective π},
          ∑' ι : {ι : Fin r → α // Function.Injective ι},
            ∏ u : Fin r, (w (ι.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s)) :=
      hsum_all.congr_fun fun ⟨π, ι⟩ => by
        dsimp only
        rw [Finset.sum_eq_single π (fun π' _ hne => if_neg (Ne.symm hne)) (fun h => absurd (Finset.mem_univ π) h),
          if_pos rfl]
    exact hsum_all'.unique hhs3
  constructor
  · intro r π
    exact (hsum_pair_r r).1.comp_injective
      (i := fun ι : {ι : Fin r → α // Function.Injective ι} => (π, ι))
      (fun _ _ h => (Prod.mk.inj h).2)
  · rw [← hpi.2]
    have hsimp : ∀ r ∈ Finset.range (k + 1),
        (1 / (r.factorial : ℝ)) *
          (∑ π : {π : Fin k → Fin r // Function.Surjective π},
            ∑' ι : {ι : Fin r → α // Function.Injective ι},
              ∏ u : Fin r, (w (ι.1 u)) ^ (∑ s : Fin k with π.1 s = u, d s)) =
        ∑' f : F_r r, ∏ s : Fin k, (w (f.1 s)) ^ (d s) := by
      intro r _
      rw [(hsum_pair_r r).2]
      have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hrf]
    rw [Finset.sum_congr rfl hsimp]
    -- Partition Fin k → α by (Finset.univ.image f).card ∈ range (k + 1)
    have hpart : ∀ r ∈ Finset.range (k + 1),
        HasSum (fun f : Fin k → α => if (Finset.univ.image f).card = r then ∏ s : Fin k, (w (f s)) ^ (d s) else 0)
          (∑' f : F_r r, ∏ s : Fin k, (w (f.1 s)) ^ (d s)) := by
      intro r _
      rw [← Subtype.val_injective.hasSum_iff]
      · convert (hsum_Fr r).hasSum using 1
        funext f
        simp [f.2]
      · intro f hf
        have hne : (Finset.univ.image f).card ≠ r := fun heq => hf ⟨⟨f, heq⟩, rfl⟩
        simp [hne]
    have hsum_all := hasSum_sum hpart
    have hfun : (fun f : Fin k → α => ∑ r ∈ Finset.range (k + 1),
        if (Finset.univ.image f).card = r then ∏ s : Fin k, (w (f s)) ^ (d s) else 0) =
        fun f : Fin k → α => ∏ s : Fin k, (w (f s)) ^ (d s) := by
      funext f
      rw [Finset.sum_eq_single (Finset.univ.image f).card
        (fun r _ hne => if_neg (Ne.symm hne))
        (fun h => absurd (Finset.mem_range.mpr (hcard_le f)) h), if_pos rfl]
    rw [hfun] at hsum_all
    exact hsum_all.tsum_eq

lemma pb_integrable_finset_sum {Θ ι : Type*} [MeasurableSpace Θ]
    (ν : MeasureTheory.Measure Θ) (s : Finset ι) (f : ι → Θ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) ν) :
    MeasureTheory.Integrable (fun θ => ∑ i ∈ s, f i θ) ν := by
  induction s using Finset.induction_on with
  | empty => simpa using MeasureTheory.integrable_zero Θ ℝ ν
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma pb_integral_finset_sum {Θ ι : Type*} [MeasurableSpace Θ]
    (ν : MeasureTheory.Measure Θ) (s : Finset ι) (f : ι → Θ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) ν) :
    ∫ θ, (∑ i ∈ s, f i θ) ∂ν = ∑ i ∈ s, ∫ θ, f i θ ∂ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (pb_integrable_finset_sum ν s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma pb_tendsto_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma pb_integral_mono_pd1
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (l : List ℕ) :
    ∫ θ, pb_mono l (P θ) ∂ν =
      ∑ r ∈ Finset.range (l.length + 1), (1 / (r.factorial : ℝ)) *
        ∑ π : {π : Fin l.length → Fin r // Function.Surjective π},
          (∏ u : Fin r, (((∑ s : Fin l.length with π.1 s = u, (l[s] + 1)) - 1).factorial : ℝ)) /
            ((∑ u : Fin r, ∑ s : Fin l.length with π.1 s = u, (l[s] + 1)).factorial : ℝ) := by
  have hP_eq_W : ∀ θ, pb_mono l (P θ) = pb_mono l (pb_gemW U θ) := by
    intro θ
    obtain ⟨_, e, he⟩ := hPgem θ
    unfold pb_mono pb_psum
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← e.tsum_eq (fun i => (pb_gemW U θ i) ^ (l[s] + 1))]
    congr 1; funext i; simp [pb_gemW, he i]
  simp_rw [hP_eq_W]
  have hw_pow_le : ∀ (θ : Θ) (i : ℕ) (m : ℕ), 1 ≤ m → (pb_gemW U θ i) ^ m ≤ pb_gemW U θ i := by
    intro θ i m hm
    have hpos := (pb_gemW_pos U hU01 θ i).le
    have hle1 : pb_gemW U θ i ≤ 1 := le_trans
      ((pb_gemW_summable U hU01 θ).le_tsum i (fun j _ => (pb_gemW_pos U hU01 θ j).le))
      (pb_gemW_tsum_le_one U hU01 θ)
    rw [← Nat.sub_add_cancel hm, pow_succ]
    calc (pb_gemW U θ i) ^ (m - 1) * pb_gemW U θ i
        ≤ 1 * pb_gemW U θ i := mul_le_mul_of_nonneg_right (pow_le_one₀ hpos hle1) hpos
      _ = pb_gemW U θ i := one_mul _
  have hw_sum : ∀ (θ : Θ) (s : Fin l.length), Summable (fun i : ℕ => (pb_gemW U θ i) ^ (l[s] + 1)) := fun θ s =>
    Summable.of_nonneg_of_le (fun i => pow_nonneg (pb_gemW_pos U hU01 θ i).le _)
      (fun i => hw_pow_le θ i (l[s] + 1) (by omega)) (pb_gemW_summable U hU01 θ)
  have hexp : ∀ θ : Θ,
      pb_mono l (pb_gemW U θ) =
        ∑ r ∈ Finset.range (l.length + 1), (1 / (r.factorial : ℝ)) *
          ∑ π : {π : Fin l.length → Fin r // Function.Surjective π},
            ∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
              ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (∑ s : Fin l.length with π.1 s = u, (l[s] + 1)) := by
    intro θ
    exact (pb_prod_tsum_surj (fun s : Fin l.length => l[s] + 1) (pb_gemW U θ)
      (fun i => (pb_gemW_pos U hU01 θ i).le) (hw_sum θ)).2
  simp_rw [hexp]
  have hmeas_W : ∀ i, Measurable (fun θ => pb_gemW U θ i) := fun i =>
    ((measurable_pi_apply i).comp hU).mul
      (Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j).comp hU))
  have hint_inner : ∀ (r : ℕ) (π : {π : Fin l.length → Fin r // Function.Surjective π}),
      MeasureTheory.Integrable (fun θ =>
        ∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
          ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (∑ s : Fin l.length with π.1 s = u, (l[s] + 1))) ν := by
    intro r π
    let a : Fin r → ℕ := fun u => ∑ s : Fin l.length with π.1 s = u, (l[s] + 1)
    have ha_pos : ∀ u : Fin r, 1 ≤ a u := by
      intro u
      obtain ⟨s₀, hs₀⟩ := π.2 u
      have hm : s₀ ∈ Finset.univ.filter (fun s : Fin l.length => π.1 s = u) := by simp [hs₀]
      have hle := Finset.single_le_sum (f := fun s : Fin l.length => l[s] + 1)
        (fun _ _ => Nat.zero_le _) hm
      dsimp only [a]; omega
    have hnn : ∀ θ, 0 ≤ ∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
        ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u) := fun θ =>
      tsum_nonneg fun ι => Finset.prod_nonneg fun u _ => pow_nonneg (pb_gemW_pos U hU01 θ _).le _
    have hle1 : ∀ θ, (∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
        ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) ≤ 1 := by
      intro θ
      have hsum_all := pb_tsum_pi_prod_gen (fun u i => (pb_gemW U θ i) ^ (a u))
        (fun u i => pow_nonneg (pb_gemW_pos U hU01 θ i).le _) (fun u =>
          Summable.of_nonneg_of_le (fun i => pow_nonneg (pb_gemW_pos U hU01 θ i).le _)
            (fun i => hw_pow_le θ i (a u) (ha_pos u)) (pb_gemW_summable U hU01 θ))
      have hsub : ∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
          ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u) ≤
          ∑' g : Fin r → ℕ, ∏ u : Fin r, (pb_gemW U θ (g u)) ^ (a u) :=
        Summable.tsum_subtype_le (fun g : Fin r → ℕ => ∏ u : Fin r, (pb_gemW U θ (g u)) ^ (a u))
          {g : Fin r → ℕ | Function.Injective g}
          (fun g => Finset.prod_nonneg fun u _ => pow_nonneg (pb_gemW_pos U hU01 θ _).le _) hsum_all.1
      rw [hsum_all.2] at hsub
      refine le_trans hsub ?_
      refine Finset.prod_le_one₀ (fun u _ => tsum_nonneg fun i => pow_nonneg (pb_gemW_pos U hU01 θ i).le _)
        fun u _ => ?_
      calc ∑' i, (pb_gemW U θ i) ^ (a u)
          ≤ ∑' i, pb_gemW U θ i :=
            Summable.tsum_le_tsum (fun i => hw_pow_le θ i (a u) (ha_pos u))
              (Summable.of_nonneg_of_le (fun i => pow_nonneg (pb_gemW_pos U hU01 θ i).le _)
                (fun i => hw_pow_le θ i (a u) (ha_pos u)) (pb_gemW_summable U hU01 θ))
              (pb_gemW_summable U hU01 θ)
        _ ≤ 1 := pb_gemW_tsum_le_one U hU01 θ
    have hmeas_tsum : Measurable (fun θ =>
        ∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
          ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) := by
      obtain ⟨enum, henum_inj⟩ := exists_injective_nat {ι : Fin r → ℕ // Function.Injective ι}
      have hmeas_one : ∀ ι : {ι : Fin r → ℕ // Function.Injective ι},
          Measurable (fun θ => ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) := fun ι =>
        Finset.measurable_prod _ fun u _ => (hmeas_W (ι.1 u)).pow_const (a u)
      let F : ℕ → Θ → ℝ := fun m θ =>
        if h : ∃ ι, enum ι = m then
          ∏ u : Fin r, (pb_gemW U θ ((Classical.choose h).1 u)) ^ (a u)
        else 0
      have hF_meas : ∀ m, Measurable (F m) := fun m => by
        by_cases h : ∃ ι, enum ι = m
        · have hfun : F m = fun θ => ∏ u : Fin r, (pb_gemW U θ ((Classical.choose h).1 u)) ^ (a u) := by
            funext θ; simp only [F, dif_pos h]
          rw [hfun]; exact hmeas_one _
        · have hfun : F m = fun _ => 0 := by
            funext θ; simp only [F, dif_neg h]
          rw [hfun]; exact measurable_const
      have hF_eval : ∀ (ι : {ι : Fin r → ℕ // Function.Injective ι}) (θ : Θ),
          F (enum ι) θ = ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u) := by
        intro ι θ
        have hex : ∃ ι', enum ι' = enum ι := ⟨ι, rfl⟩
        simp only [F, dif_pos hex]
        have hch : Classical.choose hex = ι := henum_inj (Classical.choose_spec hex)
        rw [hch]
      have hF_off : ∀ (m : ℕ) (θ : Θ), m ∉ Set.range enum → F m θ = 0 := by
        intro m θ hm
        have hnot : ¬ ∃ ι, enum ι = m := fun h => hm h
        simp only [F, dif_neg hnot]
      have hF_supp : ∀ θ, Function.support (fun m => F m θ) ⊆ Set.range enum := by
        intro θ m hm
        by_contra hnot
        exact hm (hF_off m θ hnot)
      have htsum_eq : ∀ θ, (∑' ι : {ι : Fin r → ℕ // Function.Injective ι},
          ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) = ∑' m : ℕ, F m θ := by
        intro θ
        rw [← henum_inj.tsum_eq (f := fun m => F m θ) (hF_supp θ)]
        congr 1; funext ι; exact (hF_eval ι θ).symm
      have hF_sum : ∀ θ, Summable (fun m => F m θ) := by
        intro θ
        have h1 : Summable (fun ι : {ι : Fin r → ℕ // Function.Injective ι} =>
            ∏ u : Fin r, (pb_gemW U θ (ι.1 u)) ^ (a u)) :=
          (pb_prod_tsum_surj (fun s : Fin l.length => l[s] + 1) (pb_gemW U θ)
            (fun i => (pb_gemW_pos U hU01 θ i).le) (hw_sum θ)).1 r π
        rw [← henum_inj.summable_iff (fun m hm => hF_off m θ hm)]
        convert h1 using 1; funext ι; exact hF_eval ι θ
      have hmeas_F : Measurable (fun θ => ∑' m : ℕ, F m θ) := by
        refine measurable_of_tendsto_metrizable (f := fun N θ => ∑ m ∈ Finset.range N, F m θ)
          (fun N => Finset.measurable_sum _ fun m _ => hF_meas m) ?_
        rw [tendsto_pi_nhds]
        intro θ
        exact (hF_sum θ).hasSum.tendsto_sum_nat
      simpa only [htsum_eq] using hmeas_F
    refine MeasureTheory.Integrable.of_bound hmeas_tsum.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn θ)]
    exact hle1 θ
  rw [pb_integral_finset_sum ν _ _ (fun r _ =>
    (pb_integrable_finset_sum ν _ _ fun π _ => hint_inner r π).const_mul _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MeasureTheory.integral_const_mul,
    pb_integral_finset_sum ν _ _ (fun π _ => hint_inner r π)]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  refine pb_integral_inj_gemW ν U hU hU01 hUcdf _ fun u => ?_
  obtain ⟨s₀, hs₀⟩ := π.2 u
  have hm : s₀ ∈ Finset.univ.filter (fun s : Fin l.length => π.1 s = u) := by simp [hs₀]
  have hle := Finset.single_le_sum (f := fun s : Fin l.length => l[s] + 1)
    (fun _ _ => Nat.zero_le _) hm
  omega

/-! ### Section 4B: S_n orbits, marked-orbit bijection, and S_n moment convergence -/

lemma pb_perm_isPeriodicPt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ Function.periodicPts σ := by
  have hord : 0 < orderOf σ := orderOf_pos σ
  refine ⟨orderOf σ, hord, ?_⟩
  change (σ ^ orderOf σ) x = x
  rw [pow_orderOf_eq_one]
  rfl

lemma pb_minimalPeriod_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (pb_perm_isPeriodicPt σ x)

lemma pb_pow_eq_iterate {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    (σ ^ k) x = (σ^[k]) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

lemma pb_minimalPeriod_of_cycle {n m : ℕ} (hm : 0 < m) (τ : Equiv.Perm (Fin n))
    (w : Fin m → Fin n) (hw_inj : Function.Injective w)
    (hw_step : ∀ k : Fin m, τ (w k) = w ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩) :
    ∀ k : Fin m, Function.minimalPeriod τ (w k) = m := by
  have hiter : ∀ (t : ℕ) (k : Fin m), (τ^[t]) (w k) = w ⟨(k.val + t) % m, Nat.mod_lt _ hm⟩ := by
    intro t
    induction t with
    | zero =>
      intro k
      simp [Nat.mod_eq_of_lt k.isLt]
    | succ t ih =>
      intro k
      rw [Function.iterate_succ_apply', ih k, hw_step]
      congr 1
      ext
      dsimp only
      rw [Nat.mod_add_mod, Nat.add_assoc]
  intro k
  have hper : Function.IsPeriodicPt τ m (w k) := by
    change (τ^[m]) (w k) = w k
    rw [hiter m k]
    congr 1
    ext
    simp [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have hle : Function.minimalPeriod τ (w k) ≤ m := hper.minimalPeriod_le hm
  have hpos : 0 < Function.minimalPeriod τ (w k) := pb_minimalPeriod_pos τ (w k)
  have hge : m ≤ Function.minimalPeriod τ (w k) := by
    by_contra hlt
    push Not at hlt
    let p := Function.minimalPeriod τ (w k)
    have hp : (τ^[p]) (w k) = w k := Function.isPeriodicPt_minimalPeriod τ (w k)
    rw [hiter p k] at hp
    have heq := congrArg Fin.val (hw_inj hp)
    dsimp only at heq
    have hmod : (k.val + p) % m = k.val := heq
    have hlt1 : p < m := hlt
    have hklt : k.val < m := k.isLt
    by_cases hsum : k.val + p < m
    · rw [Nat.mod_eq_of_lt hsum] at hmod
      omega
    · have hsub : (k.val + p) % m = k.val + p - m := by
        have h1 : k.val + p = m + (k.val + p - m) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hmod
      omega
  omega

def pb_orbit {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => σ.SameCycle x y

def pb_orbits {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (pb_orbit σ)

lemma pb_mem_orbit_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ pb_orbit σ x ↔ σ.SameCycle x y := by
  simp [pb_orbit]

lemma pb_orbit_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    pb_orbit σ x = pb_orbit σ y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    have hx : x ∈ pb_orbit σ y := by
      rw [← h, pb_mem_orbit_iff]
    exact ((pb_mem_orbit_iff σ y x).mp hx).symm
  · intro h
    ext z
    simp only [pb_mem_orbit_iff]
    exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

lemma pb_sameCycle_iff_exists_lt_minimalPeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    σ.SameCycle x y ↔ ∃ k : Fin (Function.minimalPeriod σ x), (σ ^ k.val) x = y := by
  let L := Function.minimalPeriod σ x
  have hL : 0 < L := pb_minimalPeriod_pos σ x
  constructor
  · rintro ⟨m, rfl⟩
    let r : ℕ := (m % (L : ℤ)).toNat
    have hr_lt : r < L := by
      have h1 : 0 ≤ m % (L : ℤ) := Int.emod_nonneg m (by exact_mod_cast hL.ne')
      have h2 : m % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hL)
      omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hdiv : (L : ℤ) ∣ m - (r : ℤ) := by
      have h1 : (r : ℤ) = m % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by exact_mod_cast hL.ne'))
      rw [h1]
      exact ⟨m / (L : ℤ), by linarith [Int.mul_ediv_add_emod m (L : ℤ)]⟩
    obtain ⟨q, hq⟩ := hdiv
    have hm_eq : m = (r : ℤ) + (L : ℤ) * q := by linarith
    have hperL : ∀ t : ℤ, (σ ^ ((L : ℤ) * t)) x = x := by
      intro t
      rw [zpow_mul]
      have hL1 : (σ ^ (L : ℤ)) x = x := by
        rw [zpow_natCast, pb_pow_eq_iterate]
        exact Function.isPeriodicPt_minimalPeriod σ x
      induction t using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hL1, ih]
      | pred k ih =>
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
        have hinv : (σ ^ (L : ℤ))⁻¹ x = x := by
          apply (σ ^ (L : ℤ)).injective
          have h1 : (σ ^ (L : ℤ)) ((σ ^ (L : ℤ))⁻¹ x) = x := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [h1, hL1]
        rw [hinv, ih]
    rw [hm_eq, zpow_add, Equiv.Perm.mul_apply, hperL q, zpow_natCast]
  · rintro ⟨k, rfl⟩
    exact ⟨(k.val : ℤ), by rw [zpow_natCast]⟩

lemma pb_pow_inj_on_fin_minimalPeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Function.Injective (fun k : Fin (Function.minimalPeriod σ x) => (σ ^ k.val) x) := by
  intro k₁ k₂ h
  simp_rw [pb_pow_eq_iterate] at h
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
    (by exact k₁.isLt) (by exact k₂.isLt) h)

lemma pb_orbit_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (pb_orbit σ x).card = Function.minimalPeriod σ x := by
  have hbij : (pb_orbit σ x).card = (Finset.univ : Finset (Fin (Function.minimalPeriod σ x))).card := by
    symm
    refine Finset.card_nbij (fun k : Fin (Function.minimalPeriod σ x) => (σ ^ k.val) x) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_coe.mpr ((pb_mem_orbit_iff σ x _).mpr ⟨(k.val : ℤ), by rw [zpow_natCast]⟩)
    · intro k₁ _ k₂ _ h
      exact pb_pow_inj_on_fin_minimalPeriod σ x h
    · intro y hy
      have hy' := (pb_mem_orbit_iff σ x y).mp (Finset.mem_coe.mp hy)
      rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hy'
      obtain ⟨k, hk⟩ := hy'
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_univ k), hk⟩
  rw [hbij, Finset.card_fin]

lemma pb_minimalPeriod_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : Fin n}
    (h : σ.SameCycle x y) : Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  rw [← pb_orbit_card, ← pb_orbit_card, (pb_orbit_eq_iff σ x y).mpr h]

lemma pb_snP_eq_sum_orbits {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin n)) :
    pb_snP d σ = ∑ C ∈ pb_orbits σ, ((C.card : ℝ) / (n : ℝ)) ^ d := by
  unfold pb_snP
  have hdisj : Set.PairwiseDisjoint (pb_orbits σ : Set (Finset (Fin n))) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨x₂, _, rfl⟩
    have h1 := (pb_mem_orbit_iff σ x₁ z).mp hz₁
    have h2 := (pb_mem_orbit_iff σ x₂ z).mp hz₂
    exact hne ((pb_orbit_eq_iff σ x₁ x₂).mpr (h1.trans h2.symm))
  have hcover : (pb_orbits σ).biUnion id = (Finset.univ : Finset (Fin n)) := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨pb_orbit σ z, Finset.mem_image_of_mem _ (Finset.mem_univ z),
      (pb_mem_orbit_iff σ z z).mpr Equiv.Perm.SameCycle.rfl⟩
  rw [← hcover, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun C hC => ?_
  rcases Finset.mem_image.mp hC with ⟨x₀, _, rfl⟩
  dsimp only [id_eq]
  have hconst : ∀ x ∈ pb_orbit σ x₀,
      ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) =
        (((pb_orbit σ x₀).card : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) := by
    intro x hx
    rw [pb_orbit_card, pb_minimalPeriod_of_sameCycle σ ((pb_mem_orbit_iff σ x₀ x).mp hx).symm]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hpow : (((pb_orbit σ x₀).card : ℝ) / (n : ℝ)) ^ d =
      (((pb_orbit σ x₀).card : ℝ) / (n : ℝ)) * (((pb_orbit σ x₀).card : ℝ) / (n : ℝ)) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [hpow]
  ring

end
end TothAddCorrProof
