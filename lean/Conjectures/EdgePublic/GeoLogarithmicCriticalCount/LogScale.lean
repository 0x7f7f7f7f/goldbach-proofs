import Conjectures.EdgePublic.GeoLogarithmicCriticalCount.PackingPotential

noncomputable section

namespace GeoLogCrit

open scoped BigOperators ENNReal NNReal Pointwise
open Set Filter Topology MeasureTheory Metric

namespace RescaledCfg

variable {d N : ℕ} (cfg : RescaledCfg d N)

/-! ### Part 4: Logarithmic Scale Identity (Uniform for `2 ≤ t ≤ 2 * R`) -/

lemma kstar_eq_inv_max_pow (r : ℝ) : kstar d r = ((max 1 r) ^ d)⁻¹ := by
  unfold kstar
  split_ifs with h
  · rw [max_eq_left h, one_pow, inv_one]
  · rw [max_eq_right (not_le.mp h).le]

lemma continuous_kstar (d : ℕ) : Continuous (kstar d) := by
  have heq : kstar d = fun r : ℝ => ((max 1 r) ^ d)⁻¹ := funext fun r => by
    unfold kstar
    split_ifs with h
    · rw [max_eq_left h, one_pow, inv_one]
    · rw [max_eq_right (not_le.mp h).le]
  rw [heq]
  refine Continuous.inv₀ ((continuous_const.max continuous_id).pow d) fun r => ?_
  have : (1 : ℝ) ≤ max 1 r := le_max_left 1 r
  exact pow_ne_zero d (by linarith)

def Vdens (u : ℝ) : ℝ :=
  u ^ (d - 1) * (1 - u ^ 2 / (4 * cfg.R ^ 2)) ^ (((d : ℝ) - 2) / 2)

lemma continuous_Vdens : Continuous cfg.Vdens := by
  unfold Vdens
  have hp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr cfg.hd
    linarith
  exact (continuous_pow (d - 1)).mul ((Real.continuous_rpow_const hp).comp (by fun_prop))

lemma Vdens_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * cfg.R) : 0 ≤ cfg.Vdens u := by
  unfold Vdens
  have h1 : 0 ≤ 1 - u ^ 2 / (4 * cfg.R ^ 2) := by
    have hR := cfg.hR_pos
    have hsq : u ^ 2 ≤ 4 * cfg.R ^ 2 := by nlinarith
    have hdiv : u ^ 2 / (4 * cfg.R ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hsq
    linarith
  exact mul_nonneg (pow_nonneg hu0 _) (Real.rpow_nonneg h1 _)

lemma Vdens_le_pow {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * cfg.R) :
    cfg.Vdens u ≤ u ^ (d - 1) := by
  unfold Vdens
  have hp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr cfg.hd
    linarith
  have hR := cfg.hR_pos
  have hsq : u ^ 2 ≤ 4 * cfg.R ^ 2 := by nlinarith
  have hdiv : u ^ 2 / (4 * cfg.R ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hsq
  have h1 : 0 ≤ 1 - u ^ 2 / (4 * cfg.R ^ 2) := by linarith
  have h2 : 1 - u ^ 2 / (4 * cfg.R ^ 2) ≤ 1 := by
    have : 0 ≤ u ^ 2 / (4 * cfg.R ^ 2) := by positivity
    linarith
  have h3 := Real.rpow_le_one h1 h2 hp
  calc
    u ^ (d - 1) * (1 - u ^ 2 / (4 * cfg.R ^ 2)) ^ (((d : ℝ) - 2) / 2)
        ≤ u ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hu0 _)
    _ = u ^ (d - 1) := mul_one _

def Jint (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, kstar d u * cfg.Vdens u

lemma continuous_kstar_mul_Vdens : Continuous (fun u => kstar d u * cfg.Vdens u) :=
  (continuous_kstar d).mul cfg.continuous_Vdens

lemma integral_kstar_annulus (y : S d) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * cfg.R) :
    ∫ w in {w : S d | a ≤ cfg.dR w y ∧ cfg.dR w y ≤ b}, kstar d (cfg.dR w y) ∂(sigma d) =
      (cfg.Jint b - cfg.Jint a) / cfg.V (2 * cfg.R) := by
  have hint := integral_rescaled_annulus cfg.hd cfg.hR_pos y ha0 hab hb2
    (measurable_kstar d) (fun u hu => kstar_nonneg (ha0.trans hu.1))
    (cfg.continuous_kstar_mul_Vdens.intervalIntegrable a b)
  unfold dR
  rw [hint]
  congr 1
  unfold Jint Vdens
  exact (intervalIntegral.integral_interval_sub_left
    (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 0 b)
    (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 0 a)).symm

lemma integral_kstar_ball (y : S d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * cfg.R) :
    ∫ w in {w : S d | cfg.dR w y ≤ r}, kstar d (cfg.dR w y) ∂(sigma d) =
      cfg.Jint r / cfg.V (2 * cfg.R) := by
  have hset : {w : S d | cfg.dR w y ≤ r} = {w : S d | 0 ≤ cfg.dR w y ∧ cfg.dR w y ≤ r} := by
    ext w; simp [cfg.dR_nonneg]
  rw [hset, cfg.integral_kstar_annulus y le_rfl hr0 hr2]
  have hJ0 : cfg.Jint 0 = 0 := by simp [Jint]
  rw [hJ0, sub_zero]

lemma Jint_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * cfg.R) : 0 ≤ cfg.Jint r := by
  unfold Jint
  exact intervalIntegral.integral_nonneg hr0 fun u hu =>
    mul_nonneg (kstar_nonneg hu.1) (cfg.Vdens_nonneg hu.1 (hu.2.trans hr2))

lemma Jint_le {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * cfg.R) :
    cfg.Jint r ≤ 1 / (d : ℝ) + Real.log (max 1 r) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [max_eq_left hr1, Real.log_one, add_zero]
    have hle : cfg.Jint r ≤ cfg.V r := by
      unfold Jint V
      rw [Vvol_eq_integral cfg.hd cfg.hR_pos r]
      refine intervalIntegral.integral_mono_on hr0
        (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 0 r)
        (cfg.continuous_Vdens.intervalIntegrable 0 r) fun u hu => ?_
      have hk1 : kstar d u ≤ 1 := kstar_le_one
      calc
        kstar d u * cfg.Vdens u ≤ 1 * cfg.Vdens u :=
          mul_le_mul_of_nonneg_right hk1 (cfg.Vdens_nonneg hu.1 (hu.2.trans hr2))
        _ = cfg.Vdens u := one_mul _
    have hV : cfg.V r ≤ r ^ d / (d : ℝ) := Vvol_le_pow_div cfg.hd cfg.hR_pos hr0 hr2
    have hpow : r ^ d ≤ 1 := pow_le_one₀ hr0 hr1
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
    exact hle.trans (hV.trans (div_le_div_of_nonneg_right hpow hdpos.le))
  · rw [max_eq_right hr1.le]
    have hsplit : cfg.Jint r = cfg.Jint 1 + ∫ u in (1 : ℝ)..r, kstar d u * cfg.Vdens u := by
      unfold Jint
      exact (intervalIntegral.integral_add_adjacent_intervals
        (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 0 1)
        (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 1 r)).symm
    rw [hsplit]
    have hJ1 : cfg.Jint 1 ≤ 1 / (d : ℝ) := by
      have hle : cfg.Jint 1 ≤ cfg.V 1 := by
        unfold Jint V
        rw [Vvol_eq_integral cfg.hd cfg.hR_pos 1]
        refine intervalIntegral.integral_mono_on (by norm_num)
          (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 0 1)
          (cfg.continuous_Vdens.intervalIntegrable 0 1) fun u hu => ?_
        calc
          kstar d u * cfg.Vdens u ≤ 1 * cfg.Vdens u :=
            mul_le_mul_of_nonneg_right kstar_le_one (cfg.Vdens_nonneg hu.1 (hu.2.trans cfg.h2R_ge1))
          _ = cfg.Vdens u := one_mul _
      have hV1 := Vvol_le_pow_div cfg.hd cfg.hR_pos (by norm_num : (0 : ℝ) ≤ 1) cfg.h2R_ge1
      simpa using hle.trans hV1
    have htail : ∫ u in (1 : ℝ)..r, kstar d u * cfg.Vdens u ≤ Real.log r := by
      have hlog : ∫ u in (1 : ℝ)..r, u⁻¹ = Real.log r := by
        rw [integral_inv_of_pos (by norm_num) (by linarith), div_one]
      rw [← hlog]
      refine intervalIntegral.integral_mono_on hr1.le
        (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 1 r)
        (ContinuousOn.intervalIntegrable (by
          refine ContinuousOn.inv₀ continuousOn_id fun u hu => ?_
          rw [Set.uIcc_of_le hr1.le] at hu
          linarith [hu.1])) fun u hu => ?_
      have hu1 : 1 ≤ u := hu.1
      have hupos : 0 < u := by linarith
      rw [kstar_eq_inv_pow hu1]
      have hVd := cfg.Vdens_le_pow hupos.le (hu.2.trans hr2)
      calc
        (u ^ d)⁻¹ * cfg.Vdens u ≤ (u ^ d)⁻¹ * u ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hVd (by positivity)
        _ = u⁻¹ := by
          have hud : u ^ d = u ^ (d - 1) * u := by
            rw [← pow_succ, Nat.sub_add_cancel (by have := cfg.hd; omega)]
          rw [hud]
          have hu1n : u ^ (d - 1) ≠ 0 := pow_ne_zero _ hupos.ne'
          field_simp
    linarith

lemma Jint_ge {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * cfg.R) :
    Real.log (1 + r) - Real.log 2 - (d : ℝ) / 4 ≤ cfg.Jint r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hlog : Real.log (1 + r) ≤ Real.log 2 :=
      Real.log_le_log (by linarith) (by linarith)
    have hnn := cfg.Jint_nonneg hr0 hr2
    have hdnn : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
    linarith
  · have hsplit : cfg.Jint r = cfg.Jint 1 + ∫ u in (1 : ℝ)..r, kstar d u * cfg.Vdens u := by
      unfold Jint
      exact (intervalIntegral.integral_add_adjacent_intervals
        (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 0 1)
        (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 1 r)).symm
    have hJ1_nn : 0 ≤ cfg.Jint 1 := cfg.Jint_nonneg (by norm_num) cfg.h2R_ge1
    have hinv_int : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 r :=
      ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun u hu => by
        rw [Set.uIcc_of_le hr1.le] at hu; linarith [hu.1])
    have hdiff_le : ∫ u in (1 : ℝ)..r, (u⁻¹ - kstar d u * cfg.Vdens u) ≤ (d : ℝ) / 4 := by
      have hlin : ∫ u in (1 : ℝ)..r, ((d : ℝ) / (8 * cfg.R ^ 2)) * u =
          ((d : ℝ) / (16 * cfg.R ^ 2)) * (r ^ 2 - 1) := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      have hlin_le : ((d : ℝ) / (16 * cfg.R ^ 2)) * (r ^ 2 - 1) ≤ (d : ℝ) / 4 := by
        have hR := cfg.hR_pos
        have hr2_le : r ^ 2 - 1 ≤ 4 * cfg.R ^ 2 := by nlinarith
        calc
          ((d : ℝ) / (16 * cfg.R ^ 2)) * (r ^ 2 - 1)
              ≤ ((d : ℝ) / (16 * cfg.R ^ 2)) * (4 * cfg.R ^ 2) :=
                mul_le_mul_of_nonneg_left hr2_le (by positivity)
          _ = (d : ℝ) / 4 := by
                have hR2 : cfg.R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
                field_simp
                ring
      refine le_trans ?_ (hlin.le.trans hlin_le)
      refine intervalIntegral.integral_mono_on hr1.le
        (hinv_int.sub (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 1 r))
        ((continuous_const.mul continuous_id).intervalIntegrable 1 r) fun u hu => ?_
      have hu1 : 1 ≤ u := hu.1
      have hupos : 0 < u := by linarith
      have huR : u / cfg.R ≤ 2 := (div_le_iff₀ cfg.hR_pos).mpr (hu.2.trans hr2)
      have hfac := (one_sub_Adens_factor_le cfg.hd (div_nonneg hupos.le cfg.hR_pos.le) huR).2
      have harg : (u / cfg.R) ^ 2 / 4 = u ^ 2 / (4 * cfg.R ^ 2) := by rw [div_pow]; ring
      rw [harg] at hfac
      rw [kstar_eq_inv_pow hu1]
      unfold Vdens
      have hsimp : (u ^ d)⁻¹ * u ^ (d - 1) = u⁻¹ := by
        have hud : u ^ d = u ^ (d - 1) * u := by
          rw [← pow_succ, Nat.sub_add_cancel (by have := cfg.hd; omega)]
        rw [hud]
        have hu1n : u ^ (d - 1) ≠ 0 := pow_ne_zero _ hupos.ne'
        field_simp
      have hrew : u⁻¹ - (u ^ d)⁻¹ * (u ^ (d - 1) * (1 - u ^ 2 / (4 * cfg.R ^ 2)) ^ (((d : ℝ) - 2) / 2)) =
          u⁻¹ * (1 - (1 - u ^ 2 / (4 * cfg.R ^ 2)) ^ (((d : ℝ) - 2) / 2)) := by
        rw [← mul_assoc, hsimp]; ring
      rw [hrew]
      calc
        u⁻¹ * (1 - (1 - u ^ 2 / (4 * cfg.R ^ 2)) ^ (((d : ℝ) - 2) / 2))
            ≤ u⁻¹ * ((d : ℝ) / 8 * (u / cfg.R) ^ 2) :=
              mul_le_mul_of_nonneg_left hfac (inv_nonneg.mpr hupos.le)
        _ = (d : ℝ) / (8 * cfg.R ^ 2) * u := by
              rw [div_pow]
              have hun : u ≠ 0 := hupos.ne'
              have hR2 : cfg.R ^ 2 ≠ 0 := pow_ne_zero 2 cfg.hR_pos.ne'
              field_simp
    have hlog_eq : ∫ u in (1 : ℝ)..r, u⁻¹ = Real.log r := by
      rw [integral_inv_of_pos (by norm_num) (by linarith), div_one]
    have hsub_eq := intervalIntegral.integral_sub hinv_int
      (cfg.continuous_kstar_mul_Vdens.intervalIntegrable 1 r)
    rw [hlog_eq] at hsub_eq
    have hlog_cmp : Real.log (1 + r) - Real.log 2 ≤ Real.log r := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_le_log (by linarith) (by linarith)
    linarith

/-! ### Center Sum `I₁` and Layer Cake Identity -/

lemma continuous_V : Continuous cfg.V := by
  unfold V Vvol Afunc
  exact continuous_const.mul
    ((intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_Adens cfg.hd a b) 0).comp
      (continuous_id.div_const cfg.R))

lemma intervalIntegrable_m_div (z : S d) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * cfg.R) :
    IntervalIntegrable (fun u : ℝ => cfg.m z u / u) volume a b := by
  have heq : (fun u : ℝ => cfg.m z u / u) =
      fun u : ℝ => ∑ i : Fin N,
        Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (s * cfg.V s)⁻¹) u := by
    funext u
    unfold m cntClosed
    rw [div_div, mul_comm (cfg.V u) u, div_eq_mul_inv, Finset.card_filter, Nat.cast_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : cfg.dR z (cfg.x i) ≤ u <;> simp [Set.indicator, h]
  rw [heq]
  have hint_each : ∀ i : Fin N,
      IntervalIntegrable (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (s * cfg.V s)⁻¹)) volume a b := by
    intro i
    have hcont : ContinuousOn (fun s : ℝ => (s * cfg.V s)⁻¹) (Icc a b) := by
      refine ContinuousOn.inv₀ (continuous_id.mul cfg.continuous_V).continuousOn ?_
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      exact mul_ne_zero hs0.ne' (Vvol_pos cfg.hd cfg.hR_pos hs0 (hs.2.trans hb)).ne'
    have hint_full : IntervalIntegrable (fun s : ℝ => (s * cfg.V s)⁻¹) volume a b :=
      hcont.intervalIntegrable_of_Icc hab
    have hmeas : Measurable (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (s * cfg.V s)⁻¹)) :=
      ((continuous_id.mul cfg.continuous_V).measurable.inv).indicator measurableSet_Ici
    have h1 : IntegrableOn (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (s * cfg.V s)⁻¹)) (Ioc a b) volume := by
      refine Integrable.mono hint_full.1 hmeas.aestronglyMeasurable ?_
      filter_upwards with s
      by_cases hs : s ∈ Ici (cfg.dR z (cfg.x i))
      · simp [Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem hs]; positivity
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr h1
  have hsum_eq : (fun u : ℝ => ∑ i : Fin N,
      Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (s * cfg.V s)⁻¹) u) =
      ∑ i : Fin N, Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (s * cfg.V s)⁻¹) := by
    funext u; simp [Finset.sum_apply]
  rw [hsum_eq]
  exact IntervalIntegrable.sum (Finset.univ : Finset (Fin N))
    (f := fun i : Fin N => Set.indicator (Ici (cfg.dR z (cfg.x i)))
      (fun s : ℝ => (s * cfg.V s)⁻¹)) fun i _ => hint_each i

lemma intervalIntegrable_cntClosed_div (z : S d) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹) volume a b := by
  have heq : (fun u : ℝ => (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹) =
      fun u : ℝ => ∑ i : Fin N,
        Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u := by
    funext u
    unfold cntClosed
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : cfg.dR z (cfg.x i) ≤ u <;> simp [Set.indicator, h]
  rw [heq]
  have hint_each : ∀ i : Fin N,
      IntervalIntegrable (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹)) volume a b := by
    intro i
    have hcont : ContinuousOn (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) (Icc a b) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (continuous_pow (d + 1)).continuousOn
        fun s hs => pow_ne_zero (d + 1) (by linarith [hs.1]))
    have hint_full : IntervalIntegrable (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) volume a b :=
      hcont.intervalIntegrable_of_Icc hab
    have hmeas : Measurable (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹)) :=
      (measurable_const.mul (measurable_id.pow_const (d + 1)).inv).indicator measurableSet_Ici
    have h1 : IntegrableOn (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹)) (Ioc a b) volume := by
      refine Integrable.mono hint_full.1 hmeas.aestronglyMeasurable ?_
      filter_upwards with s
      by_cases hs : s ∈ Ici (cfg.dR z (cfg.x i))
      · simp [Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem hs]; positivity
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr h1
  have hsum_eq : (fun u : ℝ => ∑ i : Fin N,
      Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u) =
      ∑ i : Fin N, Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) := by
    funext u; simp [Finset.sum_apply]
  rw [hsum_eq]
  exact IntervalIntegrable.sum (Finset.univ : Finset (Fin N))
    (f := fun i : Fin N => Set.indicator (Ici (cfg.dR z (cfg.x i)))
      (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹)) fun i _ => hint_each i

lemma layer_cake_kstar (z : S d) {t : ℝ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t),
        (kstar d (cfg.dR z (cfg.x i)) - (t ^ d)⁻¹) =
      ∫ u in (1 : ℝ)..t, (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹ := by
  have heq : (fun u : ℝ => (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹) =
      fun u : ℝ => ∑ i : Fin N,
        Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u := by
    funext u
    unfold cntClosed
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : cfg.dR z (cfg.x i) ≤ u <;> simp [Set.indicator, h]
  rw [heq]
  have hint_each : ∀ i : Fin N,
      IntervalIntegrable (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹)) volume 1 t := by
    intro i
    have hcont : ContinuousOn (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) (Icc 1 t) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (continuous_pow (d + 1)).continuousOn
        fun s hs => pow_ne_zero (d + 1) (by linarith [hs.1]))
    have hint_full : IntervalIntegrable (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) volume 1 t :=
      hcont.intervalIntegrable_of_Icc ht
    have hmeas : Measurable (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹)) :=
      (measurable_const.mul (measurable_id.pow_const (d + 1)).inv).indicator measurableSet_Ici
    have h1 : IntegrableOn (Set.indicator (Ici (cfg.dR z (cfg.x i)))
        (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹)) (Ioc 1 t) volume := by
      refine Integrable.mono hint_full.1 hmeas.aestronglyMeasurable ?_
      filter_upwards with s
      by_cases hs : s ∈ Ici (cfg.dR z (cfg.x i))
      · simp [Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem hs]; positivity
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr h1
  rw [intervalIntegral.integral_finsetSum fun i _ => hint_each i]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t)
    (fun i => ∫ u in (1 : ℝ)..t,
      Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u)
  rw [← hsplit]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ cfg.dR z (cfg.x i) ≤ t),
      ∫ u in (1 : ℝ)..t,
        Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hgt : t < cfg.dR z (cfg.x i) := not_le.mp (Finset.mem_filter.mp hi).2
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hnot : u ∉ Ici (cfg.dR z (cfg.x i)) := by
      simp only [mem_Ici, not_le]; linarith [hu.2]
    exact Set.indicator_of_notMem hnot _
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : cfg.dR z (cfg.x i) ≤ t := (Finset.mem_filter.mp hi).2
  set r := cfg.dR z (cfg.x i)
  set r' := max 1 r
  have hr'1 : 1 ≤ r' := le_max_left 1 r
  have hr't : r' ≤ t := max_le ht hle
  have hI1 : ∫ u in (1 : ℝ)..r',
      Set.indicator (Ici r) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u = 0 := by
    rw [intervalIntegral.integral_of_le hr'1]
    rcases le_or_gt r 1 with hr1 | hr1
    · have : r' = 1 := max_eq_left hr1
      simp [this]
    · have : r' = r := max_eq_right hr1.le
      rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hnot : u ∉ Ici r := by
        simp only [mem_Ici, not_le]
        exact hu.2
      exact Set.indicator_of_notMem hnot _
  have hI2 : ∫ u in r'..t,
      Set.indicator (Ici r) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u =
      (r' ^ d)⁻¹ - (t ^ d)⁻¹ := by
    have hcongr : ∫ u in r'..t,
        Set.indicator (Ici r) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) u =
        ∫ u in r'..t, (d : ℝ) * (u ^ (d + 1))⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hr't] at hu
      have hmem : u ∈ Ici r := le_trans (le_max_right 1 r) hu.1
      exact Set.indicator_of_mem hmem _
    rw [hcongr]
    have hderiv : ∀ u ∈ uIcc r' t,
        HasDerivAt (fun s : ℝ => -((s ^ d)⁻¹)) ((d : ℝ) * (u ^ (d + 1))⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le hr't] at hu
      have hupos : 0 < u := by linarith [hu.1]
      have hpow : HasDerivAt (fun s : ℝ => s ^ d) ((d : ℝ) * u ^ (d - 1)) u := by
        simpa using hasDerivAt_pow d u
      have hinv := (hpow.inv (pow_ne_zero d hupos.ne')).neg
      convert hinv using 1
      have h2d : (u ^ d) ^ 2 = u ^ (d - 1) * u ^ (d + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; have := cfg.hd; omega
      rw [h2d]
      have hu1 : u ^ (d - 1) ≠ 0 := pow_ne_zero _ hupos.ne'
      have hu2 : u ^ (d + 1) ≠ 0 := pow_ne_zero _ hupos.ne'
      field_simp
    have hcont : ContinuousOn (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹) (Icc r' t) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (continuous_pow (d + 1)).continuousOn
        fun s hs => pow_ne_zero (d + 1) (by linarith [hs.1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hr't)]
    ring
  have hsub1 : IntervalIntegrable (Set.indicator (Ici r) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹))
      volume 1 r' := (hint_each i).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr'1 hr't))
  have hsub2 : IntervalIntegrable (Set.indicator (Ici r) (fun s : ℝ => (d : ℝ) * (s ^ (d + 1))⁻¹))
      volume r' t := (hint_each i).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hr'1 hr't))
  rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2, hI1, zero_add, hI2,
    kstar_eq_inv_max_pow]

def CI1 (d : ℕ) : ℝ :=
  C1 d * (3 : ℝ) ^ d + C1 d * (2 : ℝ) ^ d + C2 d * (d : ℝ) ^ 2 / (4 * ((d : ℝ) + 2))

lemma CI1_pos {d : ℕ} (hd : 2 ≤ d) : 0 < CI1 d := by
  unfold CI1; have := C1_pos hd; have := C2_pos hd; positivity

lemma center_near_sum_close (z : S d) {t : ℝ} (ht2 : 2 ≤ t) (htR : t ≤ 2 * cfg.R) :
    |(∑ i ∈ Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) < 2 * t),
        kstar d (cfg.dR z (cfg.x i))) -
      ∫ u in (1 : ℝ)..t, cfg.m z u / u| ≤ CI1 d := by
  set S2t := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) < 2 * t)
  set St := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t)
  set Sring := Finset.univ.filter (fun i : Fin N => t < cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) < 2 * t)
  have hdisj : Disjoint St Sring := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2.1
    linarith
  have hunion : S2t = St ∪ Sring := by
    ext i
    simp only [S2t, St, Sring, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases le_or_gt (cfg.dR z (cfg.x i)) t with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, h⟩
    · rintro (hle | ⟨_, hlt⟩)
      · linarith
      · exact hlt
  have hring_nn : 0 ≤ ∑ i ∈ Sring, kstar d (cfg.dR z (cfg.x i)) :=
    Finset.sum_nonneg fun i _ => kstar_nonneg (cfg.dR_nonneg _ _)
  have hring_le : ∑ i ∈ Sring, kstar d (cfg.dR z (cfg.x i)) ≤ C1 d * (3 : ℝ) ^ d := by
    have hterm : ∀ i ∈ Sring, kstar d (cfg.dR z (cfg.x i)) ≤ (t ^ d)⁻¹ := by
      intro i hi
      have hgt : t < cfg.dR z (cfg.x i) := (Finset.mem_filter.mp hi).2.1
      rw [kstar_eq_inv_pow (by linarith)]
      exact inv_anti₀ (pow_pos (by linarith) d) (pow_le_pow_left₀ (by linarith) hgt.le d)
    have hsub : Sring ⊆ Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 2 * t) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2.le⟩
    calc
      ∑ i ∈ Sring, kstar d (cfg.dR z (cfg.x i))
          ≤ ∑ _i ∈ Sring, (t ^ d)⁻¹ := Finset.sum_le_sum hterm
      _ = (Sring.card : ℝ) * (t ^ d)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ cfg.cntClosed z (2 * t) * (t ^ d)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            unfold cntClosed
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ (C1 d * (2 * t + 1) ^ d) * (t ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right (cfg.cntClosed_le z (by linarith)) (by positivity)
      _ ≤ (C1 d * (3 * t) ^ d) * (t ^ d)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d)
              (C1_pos cfg.hd).le
      _ = C1 d * (3 : ℝ) ^ d := by
            rw [mul_pow]
            have htn : t ^ d ≠ 0 := pow_ne_zero d (by linarith)
            field_simp
  have hlc := cfg.layer_cake_kstar z (by linarith : 1 ≤ t)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlc
  have hSt_eq : ∑ i ∈ St, kstar d (cfg.dR z (cfg.x i)) =
      cfg.cntClosed z t * (t ^ d)⁻¹ +
        ∫ u in (1 : ℝ)..t, (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹ := by
    change (∑ i ∈ St, kstar d (cfg.dR z (cfg.x i))) - cfg.cntClosed z t * (t ^ d)⁻¹ = _ at hlc
    linarith
  have hbdry_nn : 0 ≤ cfg.cntClosed z t * (t ^ d)⁻¹ := by
    unfold cntClosed; positivity
  have hbdry_le : cfg.cntClosed z t * (t ^ d)⁻¹ ≤ C1 d * (2 : ℝ) ^ d := by
    calc
      cfg.cntClosed z t * (t ^ d)⁻¹ ≤ (C1 d * (t + 1) ^ d) * (t ^ d)⁻¹ :=
        mul_le_mul_of_nonneg_right (cfg.cntClosed_le z (by linarith)) (by positivity)
      _ ≤ (C1 d * (2 * t) ^ d) * (t ^ d)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d)
          (C1_pos cfg.hd).le
      _ = C1 d * (2 : ℝ) ^ d := by
        rw [mul_pow]
        have htn : t ^ d ≠ 0 := pow_ne_zero d (by linarith)
        field_simp
  have hint_m := cfg.intervalIntegrable_m_div z (a := 1) (b := t) le_rfl (by linarith) htR
  have hint_c := cfg.intervalIntegrable_cntClosed_div z (a := 1) (b := t) le_rfl (by linarith)
  have hdiff_nn : 0 ≤ (∫ u in (1 : ℝ)..t, cfg.m z u / u) -
      ∫ u in (1 : ℝ)..t, (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹ := by
    rw [← intervalIntegral.integral_sub hint_m hint_c]
    refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have hVle : cfg.V u ≤ u ^ d / (d : ℝ) := Vvol_le_pow_div cfg.hd cfg.hR_pos hu0.le (hu.2.trans htR)
    have hVpos : 0 < cfg.V u := Vvol_pos cfg.hd cfg.hR_pos hu0 (hu.2.trans htR)
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
    have hcnt_nn : 0 ≤ cfg.cntClosed z u := by unfold cntClosed; exact Nat.cast_nonneg _
    have hstep : (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹ ≤ cfg.m z u / u := by
      unfold m
      rw [div_div, pow_succ]
      have h1 : (d : ℝ) * cfg.V u ≤ u ^ d := (le_div_iff₀' hdpos).mp hVle
      have h2 : (d : ℝ) * (cfg.V u * u) ≤ u ^ d * u := by nlinarith
      have hinv : (u ^ d * u)⁻¹ ≤ ((d : ℝ) * (cfg.V u * u))⁻¹ :=
        inv_anti₀ (by positivity) h2
      calc
        (d : ℝ) * cfg.cntClosed z u * (u ^ d * u)⁻¹
            ≤ (d : ℝ) * cfg.cntClosed z u * ((d : ℝ) * (cfg.V u * u))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = cfg.cntClosed z u / (cfg.V u * u) := by
              have hdn : (d : ℝ) ≠ 0 := hdpos.ne'
              have hVn : cfg.V u ≠ 0 := hVpos.ne'
              have hun : u ≠ 0 := hu0.ne'
              field_simp
    linarith
  have hdiff_le : (∫ u in (1 : ℝ)..t, cfg.m z u / u) -
      (∫ u in (1 : ℝ)..t, (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹) ≤
        C2 d * (d : ℝ) ^ 2 / (4 * ((d : ℝ) + 2)) := by
    rw [← intervalIntegral.integral_sub hint_m hint_c]
    have hlin : ∫ u in (1 : ℝ)..t,
        (C2 d * (d : ℝ) ^ 2 / (8 * ((d : ℝ) + 2) * cfg.R ^ 2)) * u =
        (C2 d * (d : ℝ) ^ 2 / (16 * ((d : ℝ) + 2) * cfg.R ^ 2)) * (t ^ 2 - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
      have hR2 : cfg.R ^ 2 ≠ 0 := pow_ne_zero 2 cfg.hR_pos.ne'
      field_simp
      ring
    have hlin_le : (C2 d * (d : ℝ) ^ 2 / (16 * ((d : ℝ) + 2) * cfg.R ^ 2)) * (t ^ 2 - 1) ≤
        C2 d * (d : ℝ) ^ 2 / (4 * ((d : ℝ) + 2)) := by
      have hR := cfg.hR_pos
      have ht2_le : t ^ 2 - 1 ≤ 4 * cfg.R ^ 2 := by nlinarith
      have hcoef_nn : 0 ≤ C2 d * (d : ℝ) ^ 2 / (16 * ((d : ℝ) + 2) * cfg.R ^ 2) := by
        have := C2_pos cfg.hd; positivity
      calc
        _ ≤ (C2 d * (d : ℝ) ^ 2 / (16 * ((d : ℝ) + 2) * cfg.R ^ 2)) * (4 * cfg.R ^ 2) :=
          mul_le_mul_of_nonneg_left ht2_le hcoef_nn
        _ = C2 d * (d : ℝ) ^ 2 / (4 * ((d : ℝ) + 2)) := by
          have hR2 : cfg.R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
          have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
          field_simp
          ring
    refine le_trans ?_ (hlin.le.trans hlin_le)
    refine intervalIntegral.integral_mono_on (by linarith) (hint_m.sub hint_c)
      ((continuous_const.mul continuous_id).intervalIntegrable 1 t) fun u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have hVpos : 0 < cfg.V u := Vvol_pos cfg.hd cfg.hR_pos hu0 (hu.2.trans htR)
    have hsub := (pow_div_sub_Vvol_le cfg.hd cfg.hR_pos hu0.le (hu.2.trans htR)).2
    have hm_le : cfg.m z u ≤ C2 d := cfg.m_le z (by linarith [hu.1]) (hu.2.trans htR)
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
    have hrew : cfg.m z u / u - (d : ℝ) * cfg.cntClosed z u * (u ^ (d + 1))⁻¹ =
        (cfg.m z u / u) * ((d : ℝ) / u ^ d * (u ^ d / (d : ℝ) - cfg.V u)) := by
      unfold m
      rw [pow_succ]
      have hdn : (d : ℝ) ≠ 0 := hdpos.ne'
      have hun : u ≠ 0 := hu0.ne'
      have hud : u ^ d ≠ 0 := pow_ne_zero d hun
      have hVn : cfg.V u ≠ 0 := hVpos.ne'
      field_simp
    rw [hrew]
    have hfac : (d : ℝ) / u ^ d * (u ^ d / (d : ℝ) - cfg.V u) ≤
        (d : ℝ) ^ 2 / (8 * ((d : ℝ) + 2) * cfg.R ^ 2) * u ^ 2 := by
      calc
        (d : ℝ) / u ^ d * (u ^ d / (d : ℝ) - cfg.V u)
            ≤ (d : ℝ) / u ^ d * ((d : ℝ) / (8 * ((d : ℝ) + 2)) * u ^ (d + 2) / cfg.R ^ 2) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (d : ℝ) ^ 2 / (8 * ((d : ℝ) + 2) * cfg.R ^ 2) * u ^ 2 := by
              rw [pow_add u d 2]
              have hud : u ^ d ≠ 0 := pow_ne_zero d hu0.ne'
              have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
              have hR2 : cfg.R ^ 2 ≠ 0 := pow_ne_zero 2 cfg.hR_pos.ne'
              field_simp
    have hnn1 : 0 ≤ (d : ℝ) / u ^ d * (u ^ d / (d : ℝ) - cfg.V u) :=
      mul_nonneg (by positivity) (pow_div_sub_Vvol_le cfg.hd cfg.hR_pos hu0.le (hu.2.trans htR)).1
    have hm_div : cfg.m z u / u ≤ C2 d / u := div_le_div_of_nonneg_right hm_le hu0.le
    calc
      (cfg.m z u / u) * ((d : ℝ) / u ^ d * (u ^ d / (d : ℝ) - cfg.V u))
          ≤ (C2 d / u) * ((d : ℝ) ^ 2 / (8 * ((d : ℝ) + 2) * cfg.R ^ 2) * u ^ 2) :=
            mul_le_mul hm_div hfac hnn1 (by have := C2_pos cfg.hd; positivity)
      _ = (C2 d * (d : ℝ) ^ 2 / (8 * ((d : ℝ) + 2) * cfg.R ^ 2)) * u := by
            have hun : u ≠ 0 := hu0.ne'
            field_simp
  rw [hunion, Finset.sum_union hdisj, hSt_eq, abs_le]
  unfold CI1
  constructor <;> linarith

/-! ### Elementary Harmonic-Log Sum Bound and Ball Average `I₂` -/

lemma sum_log_div_le {t : ℝ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range (Nat.floor t + 1), Real.log (2 * t / ((k : ℝ) + 1)) ≤ 4 * t := by
  set M := Nat.floor t + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hMt : t < (M : ℝ) := by push_cast [M]; exact Nat.lt_floor_add_one t
  have hM_le : (M : ℝ) ≤ 2 * t := by
    have h1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
    have h2 : (M : ℝ) = (Nat.floor t : ℝ) + 1 := by push_cast [M]; ring
    linarith
  have hsum_fact : ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.log ((k : ℝ) + 1) = Real.log (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      push_cast
      ring
  have hsum_eq : ∑ k ∈ Finset.range M, Real.log (2 * t / ((k : ℝ) + 1)) =
      (M : ℝ) * Real.log (2 * t / (M : ℝ)) + Real.log ((M : ℝ) ^ M / (M.factorial : ℝ)) := by
    have h1 : ∑ k ∈ Finset.range M, Real.log (2 * t / ((k : ℝ) + 1)) =
        ∑ k ∈ Finset.range M, (Real.log (2 * t) - Real.log ((k : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Real.log_div (by linarith) (by positivity)
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_fact M,
      Real.log_div (by linarith) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow]
    ring
  have hpow_le : (M : ℝ) ^ M / (M.factorial : ℝ) ≤ Real.exp (M : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M) (M + 1)
    have hsingle : (M : ℝ) ^ M / (M.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (M + 1), (M : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (M : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))
    exact hsingle.trans hsum
  have hlog_pow : Real.log ((M : ℝ) ^ M / (M.factorial : ℝ)) ≤ (M : ℝ) := by
    calc
      Real.log ((M : ℝ) ^ M / (M.factorial : ℝ)) ≤ Real.log (Real.exp (M : ℝ)) :=
        Real.log_le_log (by positivity) hpow_le
      _ = (M : ℝ) := Real.log_exp _
  have hlog_ratio : Real.log (2 * t / (M : ℝ)) ≤ 1 := by
    have hdiv_le : 2 * t / (M : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      Real.log (2 * t / (M : ℝ)) ≤ Real.log (Real.exp 1) :=
        Real.log_le_log (by positivity) (hdiv_le.trans h2e)
      _ = 1 := Real.log_exp 1
  rw [hsum_eq]
  have hterm1 : (M : ℝ) * Real.log (2 * t / (M : ℝ)) ≤ (M : ℝ) := by
    calc
      (M : ℝ) * Real.log (2 * t / (M : ℝ)) ≤ (M : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog_ratio (Nat.cast_nonneg M)
      _ = (M : ℝ) := mul_one _
  linarith

def Ca (d : ℕ) : ℝ := 2 * Real.log 2 + (d : ℝ) / 4 + 1 / (d : ℝ)
def CI2 (d : ℕ) : ℝ := (Ca d * C1 d * (3 : ℝ) ^ d + 16 * Csh d * (3 : ℝ) ^ (d - 1)) / cA d
def Clog (d : ℕ) : ℝ := Cosc d + Ctail d / 2 + CI1 d + CI2 d

lemma Ca_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Ca d := by
  unfold Ca; have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); positivity

lemma CI2_pos {d : ℕ} (hd : 2 ≤ d) : 0 < CI2 d := by
  unfold CI2; have := Ca_pos hd; have := C1_pos hd; have := Csh_pos hd; have := cA_pos hd; positivity

lemma Clog_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Clog d := by
  unfold Clog; have := Cosc_pos hd; have := Ctail_pos hd; have := CI1_pos hd; have := CI2_pos hd; positivity

lemma ball_avg_near_sum_close (z : S d) {t : ℝ} (ht2 : 2 ≤ t) (htR : t ≤ 2 * cfg.R) :
    |(cfg.V (2 * cfg.R) / cfg.V t) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) < 2 * t),
          ∫ w in {w : S d | cfg.dR w z ≤ t}, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) -
      cfg.m z t * Real.log t| ≤ CI2 d := by
  set S2t := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) < 2 * t)
  set Bz : Set (S d) := {w : S d | cfg.dR w z ≤ t}
  have hBz_meas : MeasurableSet Bz :=
    measurableSet_le (measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable)
      measurable_const
  have hk_int : ∀ y : S d, Integrable (fun w : S d => kstar d (cfg.dR w y)) (sigma d) := by
    intro y
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun w => ?_)
    · exact ((continuous_kstar d).comp (continuous_const.mul
        (continuous_subtype_val.dist continuous_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (kstar_nonneg (cfg.dR_nonneg _ _))]
      exact kstar_le_one
  -- Per-particle comparison
  have hpart : ∀ i ∈ S2t,
      |cfg.V (2 * cfg.R) * (∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) -
        (if cfg.dR z (cfg.x i) ≤ t then Real.log t else 0)| ≤
      Ca d + Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|)) := by
    intro i hi
    set v := cfg.dR z (cfg.x i)
    have hv0 : 0 ≤ v := cfg.dR_nonneg z (cfg.x i)
    have hv2t : v < 2 * t := (Finset.mem_filter.mp hi).2
    have hV2R_pos := cfg.V_two_R_pos
    have hlog_ge0 : 0 ≤ Real.log (2 * t / (1 + |t - v|)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have habs : |t - v| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    by_cases hvt : v ≤ t
    · simp only [hvt, ite_true]
      -- Lower bound: B(x_i, t - v) ⊆ Bz
      have hsub_lo : {w : S d | cfg.dR w (cfg.x i) ≤ t - v} ⊆ Bz := by
        intro w hw
        have htri := cfg.dR_triangle w (cfg.x i) z
        rw [cfg.dR_symm (cfg.x i) z] at htri
        change cfg.dR w (cfg.x i) ≤ t - v at hw
        change cfg.dR w z ≤ t
        linarith
      have hlo_int : cfg.Jint (t - v) ≤
          cfg.V (2 * cfg.R) * ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) := by
        have hmono : ∫ w in {w : S d | cfg.dR w (cfg.x i) ≤ t - v}, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) ≤
            ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) :=
          setIntegral_mono_set (hk_int (cfg.x i)).integrableOn
            (ae_of_all _ fun w => kstar_nonneg (cfg.dR_nonneg _ _)) (Eventually.of_forall hsub_lo)
        rw [cfg.integral_kstar_ball (cfg.x i) (by linarith) (by linarith)] at hmono
        exact (div_le_iff₀' hV2R_pos).mp hmono
      -- Upper bound: Bz ⊆ B(x_i, min(2R, 2t))
      set r_hi := min (2 * cfg.R) (2 * t)
      have hsub_hi : Bz ⊆ {w : S d | cfg.dR w (cfg.x i) ≤ r_hi} := by
        intro w hw
        have htri := cfg.dR_triangle w z (cfg.x i)
        change cfg.dR w z ≤ t at hw
        exact le_min (cfg.dR_le_two_R _ _) (by linarith)
      have hhi_int : cfg.V (2 * cfg.R) * ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) ≤
          cfg.Jint r_hi := by
        have hmono : ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) ≤
            ∫ w in {w : S d | cfg.dR w (cfg.x i) ≤ r_hi}, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) :=
          setIntegral_mono_set (hk_int (cfg.x i)).integrableOn
            (ae_of_all _ fun w => kstar_nonneg (cfg.dR_nonneg _ _)) (Eventually.of_forall hsub_hi)
        rw [cfg.integral_kstar_ball (cfg.x i) (le_min (by linarith [cfg.hR_pos]) (by linarith))
          (min_le_left _ _)] at hmono
        exact (le_div_iff₀' hV2R_pos).mp hmono
      have hJlo := cfg.Jint_ge (r := t - v) (by linarith) (by linarith)
      have hJhi := cfg.Jint_le (r := r_hi) (le_min (by linarith [cfg.hR_pos]) (by linarith))
        (min_le_left _ _)
      have hmax_le : max 1 r_hi ≤ 2 * t := max_le (by linarith) (min_le_right _ _)
      have hlog_hi : Real.log (max 1 r_hi) ≤ Real.log 2 + Real.log t := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by positivity) hmax_le
      have habs_tv : |t - v| = t - v := abs_of_nonneg (by linarith)
      have hlog_lo : Real.log (1 + (t - v)) = Real.log (2 * t) - Real.log (2 * t / (1 + |t - v|)) := by
        rw [habs_tv, Real.log_div (by linarith) (by linarith)]
        ring
      have hlog2t : Real.log (2 * t) = Real.log 2 + Real.log t :=
        Real.log_mul (by norm_num) (by linarith)
      rw [abs_le]
      unfold Ca
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
      have hd1_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
      constructor <;> linarith
    · simp only [hvt, ite_false, sub_zero]
      have htv : t < v := not_le.mp hvt
      have hnn : 0 ≤ cfg.V (2 * cfg.R) * ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) :=
        mul_nonneg hV2R_pos.le (setIntegral_nonneg hBz_meas fun w _ => kstar_nonneg (cfg.dR_nonneg _ _))
      set r_hi := min (2 * cfg.R) (3 * t)
      have hsub_ann : Bz ⊆ {w : S d | v - t ≤ cfg.dR w (cfg.x i) ∧ cfg.dR w (cfg.x i) ≤ r_hi} := by
        intro w hw
        change cfg.dR w z ≤ t at hw
        have htri1 := cfg.dR_triangle z w (cfg.x i)
        rw [cfg.dR_symm z w] at htri1
        have htri2 := cfg.dR_triangle w z (cfg.x i)
        exact ⟨by linarith, le_min (cfg.dR_le_two_R _ _) (by linarith)⟩
      have hvmt_le : v - t ≤ r_hi := le_min (by linarith) (by linarith)
      have hhi_int : cfg.V (2 * cfg.R) * ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) ≤
          cfg.Jint r_hi - cfg.Jint (v - t) := by
        have hmono : ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) ≤
            ∫ w in {w : S d | v - t ≤ cfg.dR w (cfg.x i) ∧ cfg.dR w (cfg.x i) ≤ r_hi},
              kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) :=
          setIntegral_mono_set (hk_int (cfg.x i)).integrableOn
            (ae_of_all _ fun w => kstar_nonneg (cfg.dR_nonneg _ _)) (Eventually.of_forall hsub_ann)
        rw [cfg.integral_kstar_annulus (cfg.x i) (by linarith) hvmt_le (min_le_left _ _)] at hmono
        exact (le_div_iff₀' hV2R_pos).mp hmono
      have hJlo := cfg.Jint_ge (r := v - t) (by linarith) (by linarith)
      have hJhi := cfg.Jint_le (r := r_hi) (by linarith) (min_le_left _ _)
      have hmax_le : max 1 r_hi ≤ 3 * t := max_le (by linarith) (min_le_right _ _)
      have hlog_hi : Real.log (max 1 r_hi) ≤ Real.log 3 + Real.log t := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by positivity) hmax_le
      have habs_tv : |t - v| = v - t := by rw [abs_of_neg (by linarith)]; ring
      have hlog_lo : Real.log (1 + (v - t)) = Real.log (2 * t) - Real.log (2 * t / (1 + |t - v|)) := by
        rw [habs_tv, Real.log_div (by linarith) (by linarith)]
        ring
      have hlog2t : Real.log (2 * t) = Real.log 2 + Real.log t :=
        Real.log_mul (by norm_num) (by linarith)
      have hlog3_le : Real.log 3 ≤ 2 * Real.log 2 := by
        have : (2 : ℝ) * Real.log 2 = Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        rw [this]
        exact Real.log_le_log (by norm_num) (by norm_num)
      rw [abs_of_nonneg hnn]
      unfold Ca
      linarith
  -- Sum the indicator main term
  have hmain : (∑ i ∈ S2t, if cfg.dR z (cfg.x i) ≤ t then Real.log t else 0) =
      cfg.cntClosed z t * Real.log t := by
    rw [← Finset.sum_filter]
    have hfilt : S2t.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t) =
        Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t) := by
      ext i
      simp only [S2t, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rfl
  -- Bound the sum of log(2t / (1 + |t - v|)) via integer layers
  have hlog_sum : ∑ i ∈ S2t, Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|)) ≤
      16 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ d := by
    set M := Nat.floor t + 1
    let layer : Fin N → ℕ := fun i => Nat.floor |t - cfg.dR z (cfg.x i)|
    have hmaps : ∀ i ∈ S2t, layer i ∈ Finset.range M := by
      intro i hi
      have hv0 := cfg.dR_nonneg z (cfg.x i)
      have hv2t := (Finset.mem_filter.mp hi).2
      have habs : |t - cfg.dR z (cfg.x i)| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono habs))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber_le : ∀ k ∈ Finset.range M,
        ∑ i ∈ S2t.filter (fun i => layer i = k),
          Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|)) ≤
        (4 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ (d - 1)) * Real.log (2 * t / ((k : ℝ) + 1)) := by
      intro k _
      set Fk := S2t.filter (fun i => layer i = k)
      have hterm_le : ∀ i ∈ Fk,
          Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|)) ≤ Real.log (2 * t / ((k : ℝ) + 1)) := by
        intro i hi
        have hk : Nat.floor |t - cfg.dR z (cfg.x i)| = k := (Finset.mem_filter.mp hi).2
        have hge : (k : ℝ) ≤ |t - cfg.dR z (cfg.x i)| := by
          rw [← hk]; exact Nat.floor_le (abs_nonneg _)
        exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
      -- Fk is covered by two shells of width ≤ 1 inside [0, 2t]
      set Sh1 := Finset.univ.filter (fun i : Fin N =>
        max 0 (t - ((k : ℝ) + 1)) ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ max 0 (t - (k : ℝ)))
      set Sh2 := Finset.univ.filter (fun i : Fin N =>
        min (2 * t) (t + (k : ℝ)) ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ min (2 * t) (t + (k : ℝ) + 1))
      have hcov : Fk ⊆ Sh1 ∪ Sh2 := by
        intro i hi
        have hi2t : cfg.dR z (cfg.x i) < 2 * t := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hk : Nat.floor |t - cfg.dR z (cfg.x i)| = k := (Finset.mem_filter.mp hi).2
        have hge : (k : ℝ) ≤ |t - cfg.dR z (cfg.x i)| := by
          rw [← hk]; exact Nat.floor_le (abs_nonneg _)
        have hlt : |t - cfg.dR z (cfg.x i)| < (k : ℝ) + 1 := by
          rw [← hk]; exact Nat.lt_floor_add_one _
        rw [Finset.mem_union]
        rcases le_or_gt (cfg.dR z (cfg.x i)) t with hle | hgt
        · left
          rw [abs_of_nonneg (by linarith)] at hge hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            max_le (cfg.dR_nonneg _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
        · right
          rw [abs_of_neg (by linarith)] at hge hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_trans (min_le_right _ _) (by linarith), le_min hi2t.le (by linarith)⟩
      have hSh1 : (Sh1.card : ℝ) ≤ 2 * Csh d * (3 * t) ^ (d - 1) := by
        have hsh := cfg.shell_card_le z (a := max 0 (t - ((k : ℝ) + 1))) (b := max 0 (t - (k : ℝ)))
          (le_max_left _ _) (max_le_max_left 0 (by linarith))
        have hdiff : max 0 (t - (k : ℝ)) - max 0 (t - ((k : ℝ) + 1)) ≤ 1 := by
          rcases le_or_gt (t - (k : ℝ)) 0 with h1 | h1
          · rw [max_eq_left h1, max_eq_left (by linarith)]; norm_num
          · rw [max_eq_right h1.le]
            rcases le_or_gt (t - ((k : ℝ) + 1)) 0 with h2 | h2
            · rw [max_eq_left h2]; linarith
            · rw [max_eq_right h2.le]; linarith
        have hb : max 0 (t - (k : ℝ)) + 1 ≤ 3 * t := by
          have : max 0 (t - (k : ℝ)) ≤ t := max_le (by linarith) (by linarith)
          linarith
        calc
          (Sh1.card : ℝ) ≤ Csh d * (max 0 (t - (k : ℝ)) - max 0 (t - ((k : ℝ) + 1)) + 1) *
              (max 0 (t - (k : ℝ)) + 1) ^ (d - 1) := hsh
          _ ≤ Csh d * (1 + 1) * (3 * t) ^ (d - 1) := by
              have h1 : Csh d * (max 0 (t - (k : ℝ)) - max 0 (t - ((k : ℝ) + 1)) + 1) ≤
                  Csh d * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (Csh_pos cfg.hd).le
              exact mul_le_mul h1 (pow_le_pow_left₀ (by linarith [le_max_left (0 : ℝ) (t - (k : ℝ))]) hb _)
                (pow_nonneg (by linarith [le_max_left (0 : ℝ) (t - (k : ℝ))]) _)
                (by have := Csh_pos cfg.hd; positivity)
          _ = 2 * Csh d * (3 * t) ^ (d - 1) := by ring
      have hSh2 : (Sh2.card : ℝ) ≤ 2 * Csh d * (3 * t) ^ (d - 1) := by
        have hsh := cfg.shell_card_le z (a := min (2 * t) (t + (k : ℝ)))
          (b := min (2 * t) (t + (k : ℝ) + 1))
          (le_min (by linarith) (by positivity)) (min_le_min_left _ (by linarith))
        have hdiff : min (2 * t) (t + (k : ℝ) + 1) - min (2 * t) (t + (k : ℝ)) ≤ 1 := by
          rcases le_or_gt (2 * t) (t + (k : ℝ)) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (by linarith)]; norm_num
          · rw [min_eq_right h1.le]
            have : min (2 * t) (t + (k : ℝ) + 1) ≤ t + (k : ℝ) + 1 := min_le_right _ _
            linarith
        have hb : min (2 * t) (t + (k : ℝ) + 1) + 1 ≤ 3 * t := by
          have : min (2 * t) (t + (k : ℝ) + 1) ≤ 2 * t := min_le_left _ _
          linarith
        calc
          (Sh2.card : ℝ) ≤ Csh d * (min (2 * t) (t + (k : ℝ) + 1) - min (2 * t) (t + (k : ℝ)) + 1) *
              (min (2 * t) (t + (k : ℝ) + 1) + 1) ^ (d - 1) := hsh
          _ ≤ Csh d * (1 + 1) * (3 * t) ^ (d - 1) := by
              have h1 : Csh d * (min (2 * t) (t + (k : ℝ) + 1) - min (2 * t) (t + (k : ℝ)) + 1) ≤
                  Csh d * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (Csh_pos cfg.hd).le
              have hnn : 0 ≤ min (2 * t) (t + (k : ℝ) + 1) + 1 := by
                have : 0 ≤ min (2 * t) (t + (k : ℝ) + 1) := le_min (by linarith) (by positivity)
                linarith
              exact mul_le_mul h1 (pow_le_pow_left₀ hnn hb _) (pow_nonneg hnn _)
                (by have := Csh_pos cfg.hd; positivity)
          _ = 2 * Csh d * (3 * t) ^ (d - 1) := by ring
      have hFk_card : (Fk.card : ℝ) ≤ 4 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ (d - 1) := by
        have hle : (Fk.card : ℝ) ≤ (Sh1.card : ℝ) + (Sh2.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le Sh1 Sh2)
        rw [mul_pow] at hSh1 hSh2
        linarith
      have hlog_nn : 0 ≤ Real.log (2 * t / ((k : ℝ) + 1)) := by
        refine Real.log_nonneg ?_
        rw [one_le_div (by positivity)]
        have hklt : k < M := Finset.mem_range.mp ‹k ∈ Finset.range M›
        have hMle : (M : ℝ) ≤ 2 * t := by
          have : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
          have : (M : ℝ) = (Nat.floor t : ℝ) + 1 := by push_cast [M]; ring
          linarith
        have hk1 : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hklt
        linarith
      calc
        ∑ i ∈ Fk, Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|))
            ≤ ∑ _i ∈ Fk, Real.log (2 * t / ((k : ℝ) + 1)) := Finset.sum_le_sum hterm_le
        _ = (Fk.card : ℝ) * Real.log (2 * t / ((k : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ (d - 1)) * Real.log (2 * t / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hFk_card hlog_nn
    calc
      ∑ k ∈ Finset.range M, ∑ i ∈ S2t.filter (fun i => layer i = k),
          Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|))
          ≤ ∑ k ∈ Finset.range M,
              (4 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ (d - 1)) * Real.log (2 * t / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum hfiber_le
      _ = (4 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ (d - 1)) *
            ∑ k ∈ Finset.range M, Real.log (2 * t / ((k : ℝ) + 1)) := by
            rw [← Finset.mul_sum]
      _ ≤ (4 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ (d - 1)) * (4 * t) :=
            mul_le_mul_of_nonneg_left (sum_log_div_le (by linarith))
              (by have := Csh_pos cfg.hd; positivity)
      _ = 16 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ d := by
            have htd : t ^ (d - 1) * t = t ^ d := by
              rw [← pow_succ, Nat.sub_add_cancel (by have := cfg.hd; omega)]
            calc
              (4 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ (d - 1)) * (4 * t)
                  = 16 * Csh d * (3 : ℝ) ^ (d - 1) * (t ^ (d - 1) * t) := by ring
              _ = 16 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ d := by rw [htd]
  -- Combine into the bound divided by V t
  have hS2t_card : (S2t.card : ℝ) ≤ C1 d * (3 : ℝ) ^ d * t ^ d := by
    have hsub : S2t ⊆ Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 2 * t) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩
    have hle1 : (S2t.card : ℝ) ≤ cfg.cntClosed z (2 * t) := by
      unfold cntClosed; exact_mod_cast Finset.card_le_card hsub
    calc
      (S2t.card : ℝ) ≤ C1 d * (2 * t + 1) ^ d := hle1.trans (cfg.cntClosed_le z (by linarith))
      _ ≤ C1 d * (3 * t) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) (C1_pos cfg.hd).le
      _ = C1 d * (3 : ℝ) ^ d * t ^ d := by rw [mul_pow]; ring
  have hVt_pos : 0 < cfg.V t := Vvol_pos cfg.hd cfg.hR_pos (by linarith) htR
  have hVt_ge : cA d * t ^ d ≤ cfg.V t := cA_mul_pow_le_Vvol cfg.hd cfg.hR_pos (by linarith) htR
  have hnum_eq : (cfg.V (2 * cfg.R) / cfg.V t) *
        (∑ i ∈ S2t, ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) - cfg.m z t * Real.log t =
      (∑ i ∈ S2t, (cfg.V (2 * cfg.R) * (∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) -
        (if cfg.dR z (cfg.x i) ≤ t then Real.log t else 0))) / cfg.V t := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmain]
    unfold m
    have hVn : cfg.V t ≠ 0 := hVt_pos.ne'
    field_simp
  rw [hnum_eq, abs_div, abs_of_pos hVt_pos, div_le_iff₀ hVt_pos]
  calc
    |∑ i ∈ S2t, (cfg.V (2 * cfg.R) * (∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) -
        (if cfg.dR z (cfg.x i) ≤ t then Real.log t else 0))|
        ≤ ∑ i ∈ S2t, |cfg.V (2 * cfg.R) * (∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) -
            (if cfg.dR z (cfg.x i) ≤ t then Real.log t else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S2t, (Ca d + Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|))) :=
        Finset.sum_le_sum hpart
    _ = (S2t.card : ℝ) * Ca d + ∑ i ∈ S2t, Real.log (2 * t / (1 + |t - cfg.dR z (cfg.x i)|)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C1 d * (3 : ℝ) ^ d * t ^ d) * Ca d + 16 * Csh d * (3 : ℝ) ^ (d - 1) * t ^ d := by
        exact add_le_add (mul_le_mul_of_nonneg_right hS2t_card (Ca_pos cfg.hd).le) hlog_sum
    _ = CI2 d * (cA d * t ^ d) := by
        unfold CI2
        have hcA : cA d ≠ 0 := (cA_pos cfg.hd).ne'
        field_simp
    _ ≤ CI2 d * cfg.V t := mul_le_mul_of_nonneg_left hVt_ge (CI2_pos cfg.hd).le

/-- **Logarithmic Scale Identity** (uniform for all `2 ≤ t ≤ 2 * R`). -/
theorem log_scale_identity (z : S d) {t : ℝ} (ht2 : 2 ≤ t) (htR : t ≤ 2 * cfg.R) :
    |cfg.m z t * Real.log t - ∫ u in (1 : ℝ)..t, cfg.m z u / u| ≤ Clog d := by
  set Bz : Set (S d) := {w : S d | cfg.dR w z ≤ t}
  set S2t := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) < 2 * t)
  set Sfar := Finset.univ.filter (fun i : Fin N => ¬ cfg.dR z (cfg.x i) < 2 * t)
  have hBz_meas : MeasurableSet Bz :=
    measurableSet_le (measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable)
      measurable_const
  have hVt_pos : 0 < cfg.V t := Vvol_pos cfg.hd cfg.hR_pos (by linarith) htR
  have hV2R_pos := cfg.V_two_R_pos
  have hBz_vol : sigma d Bz = ENNReal.ofReal (cfg.V t / cfg.V (2 * cfg.R)) :=
    sigma_rescaled_closedCap cfg.hd cfg.hR_pos z (by linarith) htR
  have hBz_real : (sigma d).real Bz = cfg.V t / cfg.V (2 * cfg.R) := by
    rw [Measure.real, hBz_vol, ENNReal.toReal_ofReal (div_nonneg hVt_pos.le hV2R_pos.le)]
  have hBz_fin : sigma d Bz ≠ ⊤ := measure_ne_top _ _
  have hk_int : ∀ y : S d, Integrable (fun w : S d => kstar d (cfg.dR w y)) (sigma d) := by
    intro y
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun w => ?_)
    · exact ((continuous_kstar d).comp (continuous_const.mul
        (continuous_subtype_val.dist continuous_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (kstar_nonneg (cfg.dR_nonneg _ _))]
      exact kstar_le_one
  have hPsi_int : IntegrableOn cfg.Psi Bz (sigma d) :=
    integrable_finsetSum _ fun i _ => (hk_int (cfg.x i)).integrableOn
  -- Step 1: |Psi z - Avg_{Bz} Psi| ≤ Cosc d
  have hosc_avg : |cfg.Psi z - (cfg.V (2 * cfg.R) / cfg.V t) * ∫ w in Bz, cfg.Psi w ∂(sigma d)| ≤
      Cosc d := by
    have hconst : cfg.Psi z = (cfg.V (2 * cfg.R) / cfg.V t) * ∫ _w in Bz, cfg.Psi z ∂(sigma d) := by
      rw [setIntegral_const, smul_eq_mul, hBz_real]
      have hVn : cfg.V t ≠ 0 := hVt_pos.ne'
      have hV2n : cfg.V (2 * cfg.R) ≠ 0 := hV2R_pos.ne'
      field_simp
    conv_lhs => rw [hconst]
    rw [← mul_sub, ← integral_sub (integrableOn_const hBz_fin) hPsi_int,
      abs_mul, abs_of_pos (div_pos hV2R_pos hVt_pos)]
    have habs_int : |∫ w in Bz, (cfg.Psi z - cfg.Psi w) ∂(sigma d)| ≤
        Cosc d * (sigma d).real Bz := by
      calc
        |∫ w in Bz, (cfg.Psi z - cfg.Psi w) ∂(sigma d)|
            ≤ ∫ w in Bz, |cfg.Psi z - cfg.Psi w| ∂(sigma d) := abs_integral_le_integral_abs
        _ ≤ ∫ _w in Bz, Cosc d ∂(sigma d) :=
            setIntegral_mono_on ((integrableOn_const hBz_fin).sub hPsi_int).abs
              (integrableOn_const hBz_fin) hBz_meas fun w _ => cfg.Psi_osc z w
        _ = (sigma d).real Bz * Cosc d := by rw [setIntegral_const, smul_eq_mul]
        _ = Cosc d * (sigma d).real Bz := mul_comm _ _
    calc
      (cfg.V (2 * cfg.R) / cfg.V t) * |∫ w in Bz, (cfg.Psi z - cfg.Psi w) ∂(sigma d)|
          ≤ (cfg.V (2 * cfg.R) / cfg.V t) * (Cosc d * (sigma d).real Bz) :=
            mul_le_mul_of_nonneg_left habs_int (div_nonneg hV2R_pos.le hVt_pos.le)
      _ = Cosc d := by
            rw [hBz_real]
            have hVn : cfg.V t ≠ 0 := hVt_pos.ne'
            have hV2n : cfg.V (2 * cfg.R) ≠ 0 := hV2R_pos.ne'
            field_simp
  -- Step 2: Far terms contribution ≤ Ctail d / 2
  have hfar_avg : |(∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) -
      (cfg.V (2 * cfg.R) / cfg.V t) *
        (∑ i ∈ Sfar, ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d))| ≤ Ctail d / 2 := by
    have hconst : (∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) =
        (cfg.V (2 * cfg.R) / cfg.V t) *
          ∫ _w in Bz, (∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) ∂(sigma d) := by
      rw [setIntegral_const, smul_eq_mul, hBz_real]
      have hVn : cfg.V t ≠ 0 := hVt_pos.ne'
      have hV2n : cfg.V (2 * cfg.R) ≠ 0 := hV2R_pos.ne'
      field_simp
    have hsum_int : ∑ i ∈ Sfar, ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d) =
        ∫ w in Bz, (∑ i ∈ Sfar, kstar d (cfg.dR w (cfg.x i))) ∂(sigma d) :=
      (integral_finsetSum Sfar fun i _ => (hk_int (cfg.x i)).integrableOn).symm
    rw [hsum_int]
    conv_lhs => rw [hconst]
    have hconst_int : IntegrableOn (fun _w : S d => ∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) Bz (sigma d) :=
      integrableOn_const hBz_fin
    have hfar_int : IntegrableOn (fun w : S d => ∑ i ∈ Sfar, kstar d (cfg.dR w (cfg.x i))) Bz (sigma d) :=
      integrable_finsetSum Sfar fun i _ => (hk_int (cfg.x i)).integrableOn
    rw [← mul_sub, ← integral_sub hconst_int hfar_int,
      abs_mul, abs_of_pos (div_pos hV2R_pos hVt_pos)]
    have hpt : ∀ w ∈ Bz,
        |(∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) -
          (∑ i ∈ Sfar, kstar d (cfg.dR w (cfg.x i)))| ≤ Ctail d / 2 := by
      intro w hw
      rw [← Finset.sum_sub_distrib]
      have hzw : cfg.dR z w ≤ t := by rw [cfg.dR_symm]; exact hw
      have htail := cfg.tail_diff_bound z w (Δ := t) (M := 2 * t) (by linarith) (by linarith) le_rfl hzw
      have hSfar_eq : Sfar = Finset.univ.filter (fun i : Fin N => 2 * t ≤ cfg.dR z (cfg.x i)) := by
        ext i; simp [Sfar, not_lt]
      rw [hSfar_eq]
      calc
        |∑ i ∈ Finset.univ.filter (fun i : Fin N => 2 * t ≤ cfg.dR z (cfg.x i)),
            (kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i)))|
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => 2 * t ≤ cfg.dR z (cfg.x i)),
                |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ Ctail d * (t / (2 * t)) := htail
        _ = Ctail d / 2 := by
              have htn : t ≠ 0 := by linarith
              field_simp
    have habs_int : |∫ w in Bz, ((∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) -
        (∑ i ∈ Sfar, kstar d (cfg.dR w (cfg.x i)))) ∂(sigma d)| ≤
        (Ctail d / 2) * (sigma d).real Bz := by
      calc
        _ ≤ ∫ w in Bz, |(∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) -
              (∑ i ∈ Sfar, kstar d (cfg.dR w (cfg.x i)))| ∂(sigma d) := abs_integral_le_integral_abs
        _ ≤ ∫ _w in Bz, (Ctail d / 2) ∂(sigma d) :=
            setIntegral_mono_on (hconst_int.sub hfar_int).abs
              (integrableOn_const hBz_fin) hBz_meas hpt
        _ = (sigma d).real Bz * (Ctail d / 2) := by rw [setIntegral_const, smul_eq_mul]
        _ = (Ctail d / 2) * (sigma d).real Bz := mul_comm _ _
    calc
      (cfg.V (2 * cfg.R) / cfg.V t) * _
          ≤ (cfg.V (2 * cfg.R) / cfg.V t) * ((Ctail d / 2) * (sigma d).real Bz) :=
            mul_le_mul_of_nonneg_left habs_int (div_nonneg hV2R_pos.le hVt_pos.le)
      _ = Ctail d / 2 := by
            rw [hBz_real]
            have hVn : cfg.V t ≠ 0 := hVt_pos.ne'
            have hV2n : cfg.V (2 * cfg.R) ≠ 0 := hV2R_pos.ne'
            field_simp
  -- Step 3: Split Psi into S2t and Sfar and combine all four bounds
  have hPsi_split : cfg.Psi z =
      (∑ i ∈ S2t, kstar d (cfg.dR z (cfg.x i))) + (∑ i ∈ Sfar, kstar d (cfg.dR z (cfg.x i))) := by
    unfold Psi
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N => cfg.dR z (cfg.x i) < 2 * t)
      (fun i => kstar d (cfg.dR z (cfg.x i)))).symm
  have hAvg_split : ∫ w in Bz, cfg.Psi w ∂(sigma d) =
      (∑ i ∈ S2t, ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) +
      (∑ i ∈ Sfar, ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d)) := by
    unfold Psi
    rw [integral_finsetSum _ fun i _ => (hk_int (cfg.x i)).integrableOn]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N => cfg.dR z (cfg.x i) < 2 * t)
      (fun i => ∫ w in Bz, kstar d (cfg.dR w (cfg.x i)) ∂(sigma d))).symm
  have hI1 := cfg.center_near_sum_close z ht2 htR
  have hI2 := cfg.ball_avg_near_sum_close z ht2 htR
  rw [hPsi_split, hAvg_split, mul_add] at hosc_avg
  rw [abs_le] at hosc_avg hfar_avg hI1 hI2 ⊢
  unfold Clog
  constructor <;> linarith

/-! ### Part 5: Backward Integration Identity and Uniform Convergence to `rhoR` -/

def Bfun (z : S d) (t : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..t, cfg.m z u / u

def bfun (z : S d) (t : ℝ) : ℝ :=
  cfg.Bfun z t / Real.log t

lemma integral_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ u in a..b, (u * (Real.log u) ^ 2)⁻¹ = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun s : ℝ => -(Real.log s)⁻¹) ((u * (Real.log u) ^ 2)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := lt_of_lt_of_le ha hu.1
    have hupos : 0 < u := by linarith
    have hlogpos : 0 < Real.log u := Real.log_pos hu1
    have h1 := ((Real.hasDerivAt_log hupos.ne').inv hlogpos.ne').neg
    convert h1 using 1
    have hun : u ≠ 0 := hupos.ne'
    have hln : Real.log u ≠ 0 := hlogpos.ne'
    field_simp
  have hcont : ContinuousOn (fun u : ℝ => (u * (Real.log u) ^ 2)⁻¹) (Icc a b) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · refine continuousOn_id.mul ?_
      exact (ContinuousOn.log continuousOn_id fun u hu => by show u ≠ 0; linarith [hu.1]).pow 2
    · intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le ha hu.1
      exact mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos hu1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  ring

lemma bfun_diff_eq (z : S d) {t T : ℝ} (ht2 : 2 ≤ t) (htT : t ≤ T) (hTR : T ≤ 2 * cfg.R) :
    cfg.bfun z T - cfg.bfun z t =
      ∫ u in t..T, (cfg.m z u * Real.log u - cfg.Bfun z u) / (u * (Real.log u) ^ 2) := by
  set f : ℝ → ℝ := fun s => cfg.m z s / s
  set g : ℝ → ℝ := fun u => (u * (Real.log u) ^ 2)⁻¹
  have ht1 : 1 < t := by linarith
  have hT1 : 1 < T := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos ht1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  -- Fubini on the triangle {(s, u) ∈ Ioc t T × Ioc t T | s ≤ u}
  have hf_meas : Measurable f := by
    have hcnt_meas : Measurable (cfg.cntClosed z) := by
      have : cfg.cntClosed z = fun s : ℝ =>
          ∑ i : Fin N, Set.indicator (Ici (cfg.dR z (cfg.x i))) (fun _ => (1 : ℝ)) s := by
        funext s; unfold cntClosed
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : cfg.dR z (cfg.x i) ≤ s <;> simp [Set.indicator, h]
      rw [this]
      exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ici
    exact (hcnt_meas.div cfg.continuous_V.measurable).div measurable_id
  have hg_meas : Measurable g :=
    (measurable_id.mul (Real.measurable_log.pow_const 2)).inv
  let F : ℝ → ℝ → ℝ := fun s u =>
    Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u)
  have hprod_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc t T)).prod (volume.restrict (Ioc t T))) := by
    have hM_meas : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
      measurableSet_le measurable_fst measurable_snd
    have hfn_meas : Measurable (Function.uncurry F) :=
      ((hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).indicator hM_meas
    rw [Measure.prod_restrict]
    have hfin_prod : IsFiniteMeasure ((volume.prod volume).restrict (Ioc t T ×ˢ Ioc t T)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    refine Integrable.of_bound hfn_meas.aestronglyMeasurable
      (C2 d * (t * (Real.log t) ^ 2)⁻¹) ?_
    filter_upwards [ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      (fun p hp => hp)] with ⟨s, u⟩ ⟨hs, hu⟩
    change ‖Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u)‖ ≤ _
    by_cases hsu : s ≤ u
    · simp only [Set.indicator_of_mem (show (s, u) ∈ {q : ℝ × ℝ | q.1 ≤ q.2} from hsu),
        Real.norm_eq_abs, abs_mul]
      have hf_nn : 0 ≤ f s := div_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Vvol_pos cfg.hd cfg.hR_pos (by linarith [hs.1]) (hs.2.trans hTR)).le) (by linarith [hs.1])
      have hf_le : f s ≤ C2 d := by
        calc
          cfg.m z s / s ≤ cfg.m z s := div_le_self (div_nonneg (Nat.cast_nonneg _)
            (Vvol_pos cfg.hd cfg.hR_pos (by linarith [hs.1]) (hs.2.trans hTR)).le) (by linarith [hs.1])
          _ ≤ C2 d := cfg.m_le z (by linarith [hs.1]) (hs.2.trans hTR)
      have hg_nn : 0 ≤ g u := inv_nonneg.mpr (mul_nonneg (by linarith [hu.1]) (sq_nonneg _))
      have hg_le : g u ≤ (t * (Real.log t) ^ 2)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have hlog_le : Real.log t ≤ Real.log u := Real.log_le_log (by linarith) hu.1.le
        exact mul_le_mul hu.1.le (pow_le_pow_left₀ hlogt.le hlog_le 2) (sq_nonneg _) (by linarith [hu.1])
      rw [abs_of_nonneg hf_nn, abs_of_nonneg hg_nn]
      exact mul_le_mul hf_le hg_le hg_nn (C2_pos cfg.hd).le
    · simp only [Set.indicator_of_notMem (show (s, u) ∉ {q : ℝ × ℝ | q.1 ≤ q.2} from hsu),
        norm_zero]
      have := C2_pos cfg.hd; positivity
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  -- Evaluate LHS of hswap: ∫ s in t..T, f s * ((log s)⁻¹ - (log T)⁻¹)
  have hLHS : ∫ s in Ioc t T, ∫ u in Ioc t T,
      Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u) =
      (∫ s in t..T, f s / Real.log s) - (cfg.Bfun z T - cfg.Bfun z t) / Real.log T := by
    have hinner : ∀ s ∈ Ioc t T,
        (∫ u in Ioc t T,
          Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u)) =
        f s * ((Real.log s)⁻¹ - (Real.log T)⁻¹) := by
      intro s hs
      have h1 : (∫ u in Ioc t T,
          Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u)) =
          ∫ u in Ioc s T, f s * g u := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with u hu
        by_cases hlt : s < u
        · by_cases huT : u ≤ T
          · have ht_u : t < u := lt_trans hs.1 hlt
            simp [Set.indicator, hlt, hlt.le, huT, ht_u]
          · simp [Set.indicator, huT]
        · have hnot : ¬ s ≤ u := fun hle => hlt (lt_of_le_of_ne hle (Ne.symm hu))
          by_cases hu_mem : u ∈ Ioc t T <;> simp [Set.indicator, hlt, hnot, hu_mem]
      rw [h1, integral_const_mul, ← intervalIntegral.integral_of_le hs.2,
        integral_inv_mul_log_sq (lt_trans ht1 hs.1) hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le htT]
    have hint_f : IntervalIntegrable f volume t T := cfg.intervalIntegrable_m_div z (by linarith) htT hTR
    have hint_f_log : IntervalIntegrable (fun s => f s * (Real.log s)⁻¹) volume t T := by
      have hcont_inv : ContinuousOn (fun s => (Real.log s)⁻¹) (uIcc t T) := by
        rw [Set.uIcc_of_le htT]
        exact ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id fun s hs => by show s ≠ 0; linarith [hs.1])
          fun s hs => (Real.log_pos (by linarith [hs.1])).ne'
      exact hint_f.mul_continuousOn hcont_inv
    have hrew : (fun s => f s * ((Real.log s)⁻¹ - (Real.log T)⁻¹)) =
        fun s => f s * (Real.log s)⁻¹ - f s * (Real.log T)⁻¹ := by funext s; ring
    rw [hrew, intervalIntegral.integral_sub hint_f_log (hint_f.mul_const _),
      intervalIntegral.integral_mul_const]
    have hBsub : ∫ s in t..T, f s = cfg.Bfun z T - cfg.Bfun z t := by
      unfold Bfun
      exact (intervalIntegral.integral_interval_sub_left
        (cfg.intervalIntegrable_m_div z le_rfl (by linarith) hTR)
        (cfg.intervalIntegrable_m_div z le_rfl (by linarith) (htT.trans hTR))).symm
    rw [hBsub]
    simp only [div_eq_mul_inv]
  -- Evaluate RHS of hswap: ∫ u in t..T, (B z u - B z t) * g u
  have hRHS : ∫ u in Ioc t T, ∫ s in Ioc t T,
      Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u) =
      ∫ u in t..T, (cfg.Bfun z u - cfg.Bfun z t) * g u := by
    have hinner : ∀ u ∈ Ioc t T,
        (∫ s in Ioc t T,
          Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u)) =
        (cfg.Bfun z u - cfg.Bfun z t) * g u := by
      intro u hu
      have h1 : (∫ s in Ioc t T,
          Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => f q.1 * g q.2) (s, u)) =
          ∫ s in Ioc t u, f s * g u := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards with s
        by_cases hsu : s ≤ u
        · by_cases hts : t < s
          · have hsT : s ≤ T := hsu.trans hu.2
            simp [Set.indicator, hsu, hts, hsT]
          · simp [Set.indicator, hts]
        · by_cases hs_mem : s ∈ Ioc t T <;> simp [Set.indicator, hsu, hs_mem]
      rw [h1, integral_mul_const, ← intervalIntegral.integral_of_le hu.1.le]
      congr 1
      unfold Bfun
      exact (intervalIntegral.integral_interval_sub_left
        (cfg.intervalIntegrable_m_div z le_rfl (by linarith [hu.1]) (hu.2.trans hTR))
        (cfg.intervalIntegrable_m_div z le_rfl (by linarith) (htT.trans hTR))).symm
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le htT]
  -- Combine hswap, hLHS, hRHS
  have hkey : (∫ s in t..T, f s / Real.log s) - (cfg.Bfun z T - cfg.Bfun z t) / Real.log T =
      ∫ u in t..T, (cfg.Bfun z u - cfg.Bfun z t) * g u := by
    rw [← hLHS, ← hRHS]
    exact hswap
  have hcont_g : ContinuousOn g (Icc t T) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_id.mul
        ((ContinuousOn.log continuousOn_id fun u hu => by show u ≠ 0; linarith [hu.1]).pow 2)
    · intro u hu
      exact mul_ne_zero (by linarith [hu.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne')
  have hint_g : IntervalIntegrable g volume t T := hcont_g.intervalIntegrable_of_Icc htT
  have hint_B_g : IntervalIntegrable (fun u => cfg.Bfun z u * g u) volume t T := by
    -- Bfun z u is continuous on [t, T]
    have hBcont : ContinuousOn (cfg.Bfun z) (Icc t T) := by
      have hint_all := cfg.intervalIntegrable_m_div z le_rfl (by linarith) hTR
      have hcont1 := intervalIntegral.continuousOn_primitive_interval' hint_all
        (Set.left_mem_uIcc)
      refine hcont1.mono ?_
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ T)]
      intro u hu
      exact ⟨by linarith [hu.1], hu.2⟩
    exact (hBcont.mul hcont_g).intervalIntegrable_of_Icc htT
  have hint_f_log : IntervalIntegrable (fun u => f u / Real.log u) volume t T := by
    have hcont_inv : ContinuousOn (fun s => (Real.log s)⁻¹) (uIcc t T) := by
      rw [Set.uIcc_of_le htT]
      exact ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id fun s hs => by show s ≠ 0; linarith [hs.1])
        fun s hs => (Real.log_pos (by linarith [hs.1])).ne'
    have h1 := (cfg.intervalIntegrable_m_div z (by linarith) htT hTR).mul_continuousOn hcont_inv
    refine h1.congr fun u _ => ?_
    dsimp only [f]
    exact (div_eq_mul_inv (cfg.m z u / u) (Real.log u)).symm
  have hsplit_RHS : ∫ u in t..T, (cfg.Bfun z u - cfg.Bfun z t) * g u =
      (∫ u in t..T, cfg.Bfun z u * g u) - cfg.Bfun z t * ((Real.log t)⁻¹ - (Real.log T)⁻¹) := by
    have hrew : (fun u => (cfg.Bfun z u - cfg.Bfun z t) * g u) =
        fun u => cfg.Bfun z u * g u - cfg.Bfun z t * g u := by funext u; ring
    rw [hrew, intervalIntegral.integral_sub hint_B_g (hint_g.const_mul _),
      intervalIntegral.integral_const_mul, integral_inv_mul_log_sq ht1 htT]
  rw [hsplit_RHS] at hkey
  have hcomb : (∫ u in t..T, f u / Real.log u) - (∫ u in t..T, cfg.Bfun z u * g u) =
      ∫ u in t..T, (cfg.m z u * Real.log u - cfg.Bfun z u) / (u * (Real.log u) ^ 2) := by
    rw [← intervalIntegral.integral_sub hint_f_log hint_B_g]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le htT] at hu
    have hun : u ≠ 0 := by linarith [hu.1]
    have hln : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
    dsimp only [f, g]
    field_simp
  unfold bfun
  rw [← hcomb]
  have h1 : cfg.Bfun z t * ((Real.log t)⁻¹ - (Real.log T)⁻¹) =
      cfg.Bfun z t / Real.log t - cfg.Bfun z t / Real.log T := by
    simp only [div_eq_mul_inv]; ring
  have h2 : (cfg.Bfun z T - cfg.Bfun z t) / Real.log T =
      cfg.Bfun z T / Real.log T - cfg.Bfun z t / Real.log T := sub_div _ _ _
  linarith

lemma bfun_and_m_close_rhoR (z : S d) {t : ℝ} (ht2 : 2 ≤ t) (htR : t ≤ 2 * cfg.R) :
    |cfg.bfun z t - cfg.rhoR| ≤ Clog d / Real.log t ∧
      |cfg.m z t - cfg.rhoR| ≤ 2 * Clog d / Real.log t := by
  have ht1 : 1 < t := by linarith
  have h2R1 : 1 < 2 * cfg.R := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos ht1
  have hlog2R : 0 < Real.log (2 * cfg.R) := Real.log_pos h2R1
  have hdiff_eq := cfg.bfun_diff_eq z ht2 htR le_rfl
  have hstep1 : |cfg.bfun z (2 * cfg.R) - cfg.bfun z t| ≤
      Clog d * ((Real.log t)⁻¹ - (Real.log (2 * cfg.R))⁻¹) := by
    rw [hdiff_eq]
    have hcont_g : ContinuousOn (fun u : ℝ => Clog d * (u * (Real.log u) ^ 2)⁻¹) (Icc t (2 * cfg.R)) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_)
      · exact continuousOn_id.mul
          ((ContinuousOn.log continuousOn_id fun u hu => by show u ≠ 0; linarith [hu.1]).pow 2)
      · intro u hu
        exact mul_ne_zero (by linarith [hu.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne')
    have hint_rhs : IntervalIntegrable (fun u : ℝ => Clog d * (u * (Real.log u) ^ 2)⁻¹)
        volume t (2 * cfg.R) := hcont_g.intervalIntegrable_of_Icc htR
    have hint_lhs : IntervalIntegrable
        (fun u => (cfg.m z u * Real.log u - cfg.Bfun z u) / (u * (Real.log u) ^ 2)) volume t (2 * cfg.R) := by
      have hcont_inv : ContinuousOn (fun s => (Real.log s)⁻¹) (uIcc t (2 * cfg.R)) := by
        rw [Set.uIcc_of_le htR]
        exact ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id fun s hs => by show s ≠ 0; linarith [hs.1])
          fun s hs => (Real.log_pos (by linarith [hs.1])).ne'
      have h1 : IntervalIntegrable (fun u => cfg.m z u / u * (Real.log u)⁻¹) volume t (2 * cfg.R) :=
        (cfg.intervalIntegrable_m_div z (by linarith) htR le_rfl).mul_continuousOn hcont_inv
      have hBcont : ContinuousOn (cfg.Bfun z) (Icc t (2 * cfg.R)) := by
        have hint_all := cfg.intervalIntegrable_m_div z le_rfl (by linarith) le_rfl
        have hcont1 := intervalIntegral.continuousOn_primitive_interval' hint_all Set.left_mem_uIcc
        refine hcont1.mono ?_
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 2 * cfg.R)]
        intro u hu; exact ⟨by linarith [hu.1], hu.2⟩
      have hcont_g0 : ContinuousOn (fun u : ℝ => (u * (Real.log u) ^ 2)⁻¹) (Icc t (2 * cfg.R)) := by
        refine ContinuousOn.inv₀ ?_ ?_
        · exact continuousOn_id.mul
            ((ContinuousOn.log continuousOn_id fun u hu => by show u ≠ 0; linarith [hu.1]).pow 2)
        · intro u hu
          exact mul_ne_zero (by linarith [hu.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne')
      have h2 : IntervalIntegrable (fun u => cfg.Bfun z u * (u * (Real.log u) ^ 2)⁻¹)
          volume t (2 * cfg.R) := (hBcont.mul hcont_g0).intervalIntegrable_of_Icc htR
      refine (h1.sub h2).congr fun u hu => ?_
      rw [Set.uIoc_of_le htR] at hu
      have hun : u ≠ 0 := by linarith [hu.1]
      have hln : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
      field_simp
    calc
      |∫ u in t..(2 * cfg.R), (cfg.m z u * Real.log u - cfg.Bfun z u) / (u * (Real.log u) ^ 2)|
          ≤ ∫ u in t..(2 * cfg.R),
              |(cfg.m z u * Real.log u - cfg.Bfun z u) / (u * (Real.log u) ^ 2)| :=
            intervalIntegral.abs_integral_le_integral_abs htR
      _ ≤ ∫ u in t..(2 * cfg.R), Clog d * (u * (Real.log u) ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on htR hint_lhs.abs hint_rhs fun u hu => ?_
            have hu2 : 2 ≤ u := le_trans ht2 hu.1
            have hden : 0 < u * (Real.log u) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
            rw [abs_div, abs_of_pos hden, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (cfg.log_scale_identity z hu2 hu.2) (inv_nonneg.mpr hden.le)
      _ = Clog d * ((Real.log t)⁻¹ - (Real.log (2 * cfg.R))⁻¹) := by
            rw [intervalIntegral.integral_const_mul, integral_inv_mul_log_sq ht1 htR]
  have hm2R : cfg.m z (2 * cfg.R) = cfg.rhoR := by
    unfold m rhoR cntClosed
    have hfilt : Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 2 * cfg.R) = Finset.univ := by
      ext i; simp [cfg.dR_le_two_R]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have h2R_close : |cfg.rhoR - cfg.bfun z (2 * cfg.R)| ≤ Clog d / Real.log (2 * cfg.R) := by
    have h := cfg.log_scale_identity z (by linarith) le_rfl
    rw [hm2R] at h
    unfold bfun
    have heq : cfg.rhoR - cfg.Bfun z (2 * cfg.R) / Real.log (2 * cfg.R) =
        (cfg.rhoR * Real.log (2 * cfg.R) - cfg.Bfun z (2 * cfg.R)) / Real.log (2 * cfg.R) := by
      field_simp [hlog2R.ne']
    rw [heq, abs_div, abs_of_pos hlog2R]
    exact div_le_div_of_nonneg_right h hlog2R.le
  have hb_close : |cfg.bfun z t - cfg.rhoR| ≤ Clog d / Real.log t := by
    have htri : |cfg.bfun z t - cfg.rhoR| ≤
        |cfg.bfun z (2 * cfg.R) - cfg.bfun z t| + |cfg.rhoR - cfg.bfun z (2 * cfg.R)| := by
      have : cfg.bfun z t - cfg.rhoR =
          -(cfg.bfun z (2 * cfg.R) - cfg.bfun z t) - (cfg.rhoR - cfg.bfun z (2 * cfg.R)) := by ring
      rw [this]
      calc
        |-(cfg.bfun z (2 * cfg.R) - cfg.bfun z t) - (cfg.rhoR - cfg.bfun z (2 * cfg.R))|
            ≤ |-(cfg.bfun z (2 * cfg.R) - cfg.bfun z t)| + |cfg.rhoR - cfg.bfun z (2 * cfg.R)| :=
              abs_sub _ _
        _ = _ := by rw [abs_neg]
    have hsum : Clog d * ((Real.log t)⁻¹ - (Real.log (2 * cfg.R))⁻¹) + Clog d / Real.log (2 * cfg.R) =
        Clog d / Real.log t := by
      simp only [div_eq_mul_inv]; ring
    linarith
  have hm_close : |cfg.m z t - cfg.rhoR| ≤ 2 * Clog d / Real.log t := by
    have hmb : |cfg.m z t - cfg.bfun z t| ≤ Clog d / Real.log t := by
      have h := cfg.log_scale_identity z ht2 htR
      unfold bfun
      have heq : cfg.m z t - cfg.Bfun z t / Real.log t =
          (cfg.m z t * Real.log t - cfg.Bfun z t) / Real.log t := by
        field_simp [hlogt.ne']
      rw [heq, abs_div, abs_of_pos hlogt]
      exact div_le_div_of_nonneg_right h hlogt.le
    have htri : |cfg.m z t - cfg.rhoR| ≤ |cfg.m z t - cfg.bfun z t| + |cfg.bfun z t - cfg.rhoR| := by
      have : cfg.m z t - cfg.rhoR = (cfg.m z t - cfg.bfun z t) + (cfg.bfun z t - cfg.rhoR) := by ring
      rw [this]; exact abs_add_le _ _
    have hsum2 : Clog d / Real.log t + Clog d / Real.log t = 2 * Clog d / Real.log t := by ring
    linarith
  exact ⟨hb_close, hm_close⟩


end RescaledCfg

end GeoLogCrit

end
