import Conjectures.EdgePublic.GeoLogarithmicCriticalCount.LogScale

noncomputable section

namespace GeoLogCrit

open scoped BigOperators ENNReal NNReal Pointwise
open Set Filter Topology MeasureTheory Metric

namespace RescaledCfg

variable {d N : ℕ} (cfg : RescaledCfg d N)

/-! ### Part 6: Forcing the Density Lower Bound `rhoR ≥ cRho` -/

def Hconst (d : ℕ) : ℝ := max 2 ((Nat.ceil (2 * Ctail d + 1) : ℕ) : ℝ)

def eps1 (d : ℕ) : ℝ :=
  min (1 / 4 : ℝ) ((cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d)) ^ ((1 : ℝ) / (d : ℝ)))

def CH (d : ℕ) : ℝ := 1 + Real.log ((Hconst d + 1) / eps1 d) / Real.log 2

def cH (d : ℕ) : ℝ := (d : ℝ) * cA d / (4 * (Hconst d) ^ d * CH d)

def T0 (d : ℕ) : ℝ :=
  max (2 * Hconst d + 1)
    (Real.exp (Real.log (2 * Hconst d) * Real.exp ((Clog d + 1) / cH d)))

def cRho (d : ℕ) : ℝ := (Real.log (T0 d))⁻¹

def R0 (d : ℕ) : ℝ := max 2 (T0 d / 2)

lemma Hconst_ge_two (d : ℕ) : 2 ≤ Hconst d := le_max_left _ _

lemma Ctail_div_Hconst_le {d : ℕ} : Ctail d / Hconst d ≤ 1 / 2 := by
  have h1 : 2 * Ctail d + 1 ≤ ((Nat.ceil (2 * Ctail d + 1) : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : ((Nat.ceil (2 * Ctail d + 1) : ℕ) : ℝ) ≤ Hconst d := le_max_right _ _
  have hHpos : 0 < Hconst d := by linarith [Hconst_ge_two d]
  rw [div_le_iff₀ hHpos]
  linarith

lemma eps1_pos {d : ℕ} (hd : 2 ≤ d) : 0 < eps1 d := by
  unfold eps1
  have := cA_pos hd
  have := C1_pos hd
  have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)

lemma eps1_le_quarter (d : ℕ) : eps1 d ≤ 1 / 4 := min_le_left _ _

lemma eps1_pow_le {d : ℕ} (hd : 2 ≤ d) :
    (eps1 d) ^ d ≤ cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d) := by
  have hmin : eps1 d ≤ (cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d)) ^ ((1 : ℝ) / (d : ℝ)) :=
    min_le_right _ _
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hbase : 0 ≤ cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d) := by
    have := cA_pos hd; have := C1_pos hd; positivity
  calc
    (eps1 d) ^ d ≤ ((cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d)) ^ ((1 : ℝ) / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (eps1_pos hd).le hmin d
    _ = (cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d)) ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    _ = cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d) := by
      rw [one_div_mul_cancel hdpos.ne', Real.rpow_one]

lemma CH_pos {d : ℕ} (hd : 2 ≤ d) : 0 < CH d := by
  unfold CH
  have hH : 2 ≤ Hconst d := Hconst_ge_two d
  have he1 : 0 < eps1 d := eps1_pos hd
  have he4 : eps1 d ≤ 1 / 4 := eps1_le_quarter d
  have hgt : 1 < (Hconst d + 1) / eps1 d := by
    rw [one_lt_div he1]; linarith
  have hlog : 0 < Real.log ((Hconst d + 1) / eps1 d) := Real.log_pos hgt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

lemma cH_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cH d := by
  unfold cH
  have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have := cA_pos hd
  have : 0 < Hconst d := by linarith [Hconst_ge_two d]
  have := CH_pos hd
  positivity

lemma T0_gt_two_H {d : ℕ} : 2 * Hconst d < T0 d := by
  unfold T0
  have h1 : 2 * Hconst d + 1 ≤ max (2 * Hconst d + 1)
      (Real.exp (Real.log (2 * Hconst d) * Real.exp ((Clog d + 1) / cH d))) := le_max_left _ _
  linarith

lemma T0_log_bound {d : ℕ} (hd : 2 ≤ d) :
    Clog d + 1 ≤ cH d * Real.log (Real.log (T0 d) / Real.log (2 * Hconst d)) := by
  have hH : 2 ≤ Hconst d := Hconst_ge_two d
  have h2H1 : 1 < 2 * Hconst d := by linarith
  have hlog2H : 0 < Real.log (2 * Hconst d) := Real.log_pos h2H1
  have hT0_ge : Real.exp (Real.log (2 * Hconst d) * Real.exp ((Clog d + 1) / cH d)) ≤ T0 d :=
    le_max_right _ _
  have hlog_ge : Real.log (2 * Hconst d) * Real.exp ((Clog d + 1) / cH d) ≤ Real.log (T0 d) := by
    calc
      Real.log (2 * Hconst d) * Real.exp ((Clog d + 1) / cH d)
          = Real.log (Real.exp (Real.log (2 * Hconst d) * Real.exp ((Clog d + 1) / cH d))) :=
            (Real.log_exp _).symm
      _ ≤ Real.log (T0 d) := Real.log_le_log (Real.exp_pos _) hT0_ge
  have hdiv_ge : Real.exp ((Clog d + 1) / cH d) ≤ Real.log (T0 d) / Real.log (2 * Hconst d) :=
    (le_div_iff₀' hlog2H).mpr hlog_ge
  have hloglog : (Clog d + 1) / cH d ≤ Real.log (Real.log (T0 d) / Real.log (2 * Hconst d)) := by
    calc
      (Clog d + 1) / cH d = Real.log (Real.exp ((Clog d + 1) / cH d)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log (T0 d) / Real.log (2 * Hconst d)) :=
        Real.log_le_log (Real.exp_pos _) hdiv_ge
  exact (div_le_iff₀' (cH_pos hd)).mp hloglog

lemma cRho_pos {d : ℕ} : 0 < cRho d := by
  unfold cRho
  have hT : 4 < T0 d := lt_of_le_of_lt (by linarith [Hconst_ge_two d]) T0_gt_two_H
  exact inv_pos.mpr (Real.log_pos (by linarith))

lemma R0_ge_two (d : ℕ) : 2 ≤ R0 d := le_max_left _ _

lemma m_lower_at_closest {i0 j0 : Fin N} (hij : i0 ≠ j0)
    (hclose : cfg.dR (cfg.x i0) (cfg.x j0) = 1)
    {t : ℝ} (ht2 : 2 ≤ t) (hHtR : Hconst d * t ≤ 2 * cfg.R) :
    cH d / Real.log t ≤ cfg.m (cfg.x i0) (Hconst d * t) := by
  set z := cfg.x i0
  set H := Hconst d
  have hH2 : 2 ≤ H := Hconst_ge_two d
  have hHpos : 0 < H := by linarith
  have htR : t ≤ 2 * cfg.R := by nlinarith
  have heps_pos : 0 < eps1 d := eps1_pos cfg.hd
  have heps_le : eps1 d ≤ 1 / 4 := eps1_le_quarter d
  set Bz : Set (S d) := {w : S d | cfg.dR w z ≤ t}
  set S2t := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 2 * t)
  set Ubad : Set (S d) := ⋃ i ∈ S2t, {w : S d | cfg.dR w (cfg.x i) < eps1 d}
  set Omega : Set (S d) := Bz \ Ubad
  have hBz_meas : MeasurableSet Bz :=
    measurableSet_le (measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable)
      measurable_const
  have hUbad_meas : MeasurableSet Ubad :=
    Finset.measurableSet_biUnion S2t fun i _ =>
      measurableSet_lt (measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable)
        measurable_const
  have hOm_meas : MeasurableSet Omega := hBz_meas.diff hUbad_meas
  have hOm_fin : sigma d Omega ≠ ⊤ := measure_ne_top _ _
  -- Step 1: Every w ∈ Omega is at distance ≥ eps1 d from all particles
  have hOm_sep : ∀ w ∈ Omega, ∀ i : Fin N, eps1 d ≤ cfg.dR w (cfg.x i) := by
    intro w ⟨hwBz, hwNot⟩ i
    by_cases hi : cfg.dR z (cfg.x i) ≤ 2 * t
    · have hi_mem : i ∈ S2t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hnot : ¬ cfg.dR w (cfg.x i) < eps1 d := fun hlt =>
        hwNot (Set.mem_biUnion hi_mem hlt)
      exact not_lt.mp hnot
    · have hi' : 2 * t < cfg.dR z (cfg.x i) := not_le.mp hi
      have htri := cfg.dR_triangle z w (cfg.x i)
      have hzw : cfg.dR z w ≤ t := by rw [cfg.dR_symm]; exact hwBz
      linarith
  -- Step 2: Volume lower bound on Omega: (sigma d).real Omega ≥ (cA d / 2) * t^d / V (2*R)
  have hOm_vol : (cA d / 2) * t ^ d / cfg.V (2 * cfg.R) ≤ (sigma d).real Omega := by
    have hBz_vol : sigma d Bz = ENNReal.ofReal (cfg.V t / cfg.V (2 * cfg.R)) :=
      sigma_rescaled_closedCap cfg.hd cfg.hR_pos z (by linarith) htR
    have hUbad_le : sigma d Ubad ≤
        ENNReal.ofReal (cfg.cntClosed z (2 * t) * (cfg.V (eps1 d) / cfg.V (2 * cfg.R))) := by
      calc
        sigma d Ubad ≤ ∑ i ∈ S2t, sigma d {w : S d | cfg.dR w (cfg.x i) < eps1 d} :=
          measure_biUnion_finset_le S2t _
        _ = ∑ _i ∈ S2t, ENNReal.ofReal (cfg.V (eps1 d) / cfg.V (2 * cfg.R)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact sigma_rescaled_openCap cfg.hd cfg.hR_pos (cfg.x i) heps_pos.le
            (by linarith [cfg.h2R_ge1])
        _ = (S2t.card : ℝ≥0∞) * ENNReal.ofReal (cfg.V (eps1 d) / cfg.V (2 * cfg.R)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (cfg.cntClosed z (2 * t) * (cfg.V (eps1 d) / cfg.V (2 * cfg.R))) := by
          unfold cntClosed
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hprod_le : cfg.cntClosed z (2 * t) * cfg.V (eps1 d) ≤ (cA d / 2) * t ^ d := by
      have hcnt : cfg.cntClosed z (2 * t) ≤ C1 d * (3 : ℝ) ^ d * t ^ d := by
        calc
          cfg.cntClosed z (2 * t) ≤ C1 d * (2 * t + 1) ^ d := cfg.cntClosed_le z (by linarith)
          _ ≤ C1 d * (3 * t) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) (C1_pos cfg.hd).le
          _ = C1 d * (3 : ℝ) ^ d * t ^ d := by rw [mul_pow]; ring
      have hVe : cfg.V (eps1 d) ≤ (eps1 d) ^ d / (d : ℝ) :=
        Vvol_le_pow_div cfg.hd cfg.hR_pos heps_pos.le (by linarith [cfg.h2R_ge1])
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
      have hVe2 : cfg.V (eps1 d) ≤ cA d / (2 * C1 d * (3 : ℝ) ^ d) := by
        calc
          cfg.V (eps1 d) ≤ (eps1 d) ^ d / (d : ℝ) := hVe
          _ ≤ (cA d * (d : ℝ) / (2 * C1 d * (3 : ℝ) ^ d)) / (d : ℝ) :=
            div_le_div_of_nonneg_right (eps1_pow_le cfg.hd) hdpos.le
          _ = cA d / (2 * C1 d * (3 : ℝ) ^ d) := by field_simp
      calc
        cfg.cntClosed z (2 * t) * cfg.V (eps1 d)
            ≤ (C1 d * (3 : ℝ) ^ d * t ^ d) * (cA d / (2 * C1 d * (3 : ℝ) ^ d)) :=
              mul_le_mul hcnt hVe2
                (Vvol_pos cfg.hd cfg.hR_pos heps_pos (by linarith [cfg.h2R_ge1])).le
                (by have := C1_pos cfg.hd; positivity)
        _ = (cA d / 2) * t ^ d := by
              have hC1 : C1 d ≠ 0 := (C1_pos cfg.hd).ne'
              field_simp
    have hVt_ge : cA d * t ^ d ≤ cfg.V t := cA_mul_pow_le_Vvol cfg.hd cfg.hR_pos (by linarith) htR
    have hdiff_ge : (cA d / 2) * t ^ d / cfg.V (2 * cfg.R) ≤
        cfg.V t / cfg.V (2 * cfg.R) - cfg.cntClosed z (2 * t) * (cfg.V (eps1 d) / cfg.V (2 * cfg.R)) := by
      have hV2R := cfg.V_two_R_pos
      rw [← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right hV2R]
      linarith
    have hmeas_ge : sigma d Bz ≤ sigma d Omega + sigma d Ubad := by
      calc
        sigma d Bz ≤ sigma d (Omega ∪ Ubad) := measure_mono (fun w hw => by
          by_cases h : w ∈ Ubad
          · exact Or.inr h
          · exact Or.inl ⟨hw, h⟩)
        _ ≤ sigma d Omega + sigma d Ubad := measure_union_le _ _
    have hreal_ge : (sigma d).real Bz ≤ (sigma d).real Omega + (sigma d).real Ubad := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hOm_fin, measure_ne_top _ _⟩) hmeas_ge
      rwa [ENNReal.toReal_add hOm_fin (measure_ne_top _ _)] at h1
    have hVt_pos : 0 < cfg.V t := Vvol_pos cfg.hd cfg.hR_pos (by linarith) htR
    have hVeps_pos : 0 < cfg.V (eps1 d) :=
      Vvol_pos cfg.hd cfg.hR_pos heps_pos (by linarith [cfg.h2R_ge1])
    have hBz_real : (sigma d).real Bz = cfg.V t / cfg.V (2 * cfg.R) := by
      rw [Measure.real, hBz_vol, ENNReal.toReal_ofReal (div_nonneg hVt_pos.le cfg.V_two_R_pos.le)]
    have hUbad_real : (sigma d).real Ubad ≤
        cfg.cntClosed z (2 * t) * (cfg.V (eps1 d) / cfg.V (2 * cfg.R)) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUbad_le
      have hnn : 0 ≤ cfg.cntClosed z (2 * t) * (cfg.V (eps1 d) / cfg.V (2 * cfg.R)) :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg hVeps_pos.le cfg.V_two_R_pos.le)
      rw [ENNReal.toReal_ofReal hnn] at h1
      exact h1
    linarith
  -- Step 3: Pointwise lower bound 1/2 ≤ ∑_{i ∈ S_Ht} (dR w (x i)^d)⁻¹ on Omega
  set S_Ht := (Finset.univ.erase i0).filter (fun i : Fin N => cfg.dR z (cfg.x i) < H * t)
  set S_far := (Finset.univ.erase i0).filter (fun i : Fin N => ¬ cfg.dR z (cfg.x i) < H * t)
  have hpt_lower : ∀ w ∈ Omega,
      (1 / 2 : ℝ) ≤ ∑ i ∈ S_Ht, (cfg.dR w (cfg.x i) ^ d)⁻¹ := by
    intro w hw
    have hw_ne : ∀ j : Fin N, j ≠ i0 → w ≠ cfg.x j := by
      intro j _ heq
      have hsep := hOm_sep w hw j
      rw [heq, cfg.dR_self] at hsep
      linarith
    have hmin := cfg.hmin i0 w hw_ne
    have hsplit_z := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0)
      (fun i : Fin N => cfg.dR z (cfg.x i) < H * t)
      (fun i => (cfg.dR z (cfg.x i) ^ d)⁻¹)
    have hsplit_w := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0)
      (fun i : Fin N => cfg.dR z (cfg.x i) < H * t)
      (fun i => (cfg.dR w (cfg.x i) ^ d)⁻¹)
    have hj0_mem : j0 ∈ S_Ht := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩, ?_⟩
      rw [hclose]; nlinarith
    have hz_near_ge : (1 : ℝ) ≤ ∑ i ∈ S_Ht, (cfg.dR z (cfg.x i) ^ d)⁻¹ := by
      have hsingle := Finset.single_le_sum (f := fun i => (cfg.dR z (cfg.x i) ^ d)⁻¹)
        (fun i _ => inv_nonneg.mpr (pow_nonneg (cfg.dR_nonneg _ _) d)) hj0_mem
      rw [hclose, one_pow, inv_one] at hsingle
      exact hsingle
    have hfar_diff : (∑ i ∈ S_far, (cfg.dR w (cfg.x i) ^ d)⁻¹) -
        (∑ i ∈ S_far, (cfg.dR z (cfg.x i) ^ d)⁻¹) ≤ 1 / 2 := by
      rw [← Finset.sum_sub_distrib]
      have hzw : cfg.dR z w ≤ t := by rw [cfg.dR_symm]; exact hw.1
      have hsub_far : S_far ⊆ Finset.univ.filter (fun i : Fin N => H * t ≤ cfg.dR z (cfg.x i)) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp (Finset.mem_filter.mp hi).2⟩
      have hcongr : ∀ i ∈ S_far,
          (cfg.dR w (cfg.x i) ^ d)⁻¹ - (cfg.dR z (cfg.x i) ^ d)⁻¹ ≤
            |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| := by
        intro i hi
        have hzi : H * t ≤ cfg.dR z (cfg.x i) := not_lt.mp (Finset.mem_filter.mp hi).2
        have htri := cfg.dR_triangle z w (cfg.x i)
        have hwi : 1 ≤ cfg.dR w (cfg.x i) := by nlinarith
        rw [kstar_eq_inv_pow (by nlinarith), kstar_eq_inv_pow hwi, abs_sub_comm]
        exact le_abs_self _
      calc
        ∑ i ∈ S_far, ((cfg.dR w (cfg.x i) ^ d)⁻¹ - (cfg.dR z (cfg.x i) ^ d)⁻¹)
            ≤ ∑ i ∈ S_far, |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| :=
              Finset.sum_le_sum hcongr
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => H * t ≤ cfg.dR z (cfg.x i)),
              |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_far (fun _ _ _ => abs_nonneg _)
        _ ≤ Ctail d * (t / (H * t)) :=
              cfg.tail_diff_bound z w (Δ := t) (M := H * t) (by linarith) (by nlinarith)
                (by nlinarith) hzw
        _ = Ctail d / H := by
              have htn : t ≠ 0 := by linarith
              field_simp
        _ ≤ 1 / 2 := Ctail_div_Hconst_le
    change ∑ j ∈ Finset.univ.erase i0, (cfg.dR z (cfg.x j) ^ d)⁻¹ ≤
      ∑ j ∈ Finset.univ.erase i0, (cfg.dR w (cfg.x j) ^ d)⁻¹ at hmin
    linarith
  -- Step 4: Integrate the pointwise lower bound over Omega
  have hint_term : ∀ i ∈ S_Ht,
      IntegrableOn (fun w : S d => (cfg.dR w (cfg.x i) ^ d)⁻¹) Omega (sigma d) := by
    intro i _
    have hmeas : Measurable (fun w : S d => (cfg.dR w (cfg.x i) ^ d)⁻¹) :=
      ((measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable).pow_const d).inv
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((eps1 d) ^ d)⁻¹ ?_
    filter_upwards [ae_restrict_mem hOm_meas] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (cfg.dR_nonneg _ _) d))]
    exact inv_anti₀ (pow_pos heps_pos d) (pow_le_pow_left₀ heps_pos.le (hOm_sep w hw i) d)
  have hint_sum : (1 / 2 : ℝ) * (sigma d).real Omega ≤
      ∑ i ∈ S_Ht, ∫ w in Omega, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d) := by
    calc
      (1 / 2 : ℝ) * (sigma d).real Omega = ∫ _w in Omega, (1 / 2 : ℝ) ∂(sigma d) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in Omega, (∑ i ∈ S_Ht, (cfg.dR w (cfg.x i) ^ d)⁻¹) ∂(sigma d) :=
        setIntegral_mono_on (integrableOn_const hOm_fin)
          (integrable_finsetSum S_Ht hint_term) hOm_meas hpt_lower
      _ = ∑ i ∈ S_Ht, ∫ w in Omega, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d) :=
        integral_finsetSum S_Ht hint_term
  -- Step 5: Upper bound each term integral over Omega by CH d * log t / V (2*R)
  have hterm_upper : ∀ i ∈ S_Ht,
      ∫ w in Omega, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d) ≤
        CH d * Real.log t / cfg.V (2 * cfg.R) := by
    intro i hi
    set r_hi := min (2 * cfg.R) ((H + 1) * t)
    set Ann : Set (S d) := {w : S d | eps1 d ≤ cfg.dR w (cfg.x i) ∧ cfg.dR w (cfg.x i) ≤ r_hi}
    have hOm_sub : Omega ⊆ Ann := by
      intro w hw
      have hiHt : cfg.dR z (cfg.x i) < H * t := (Finset.mem_filter.mp hi).2
      have htri := cfg.dR_triangle w z (cfg.x i)
      have hwBz : cfg.dR w z ≤ t := hw.1
      exact ⟨hOm_sep w hw i, le_min (cfg.dR_le_two_R _ _) (by linarith)⟩
    have hAnn_meas : MeasurableSet Ann :=
      (measurableSet_le measurable_const
        (measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable)).inter
        (measurableSet_le
          (measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable)
          measurable_const)
    have hAnn_int : IntegrableOn (fun w : S d => (cfg.dR w (cfg.x i) ^ d)⁻¹) Ann (sigma d) := by
      have hmeas : Measurable (fun w : S d => (cfg.dR w (cfg.x i) ^ d)⁻¹) :=
        ((measurable_const.mul (continuous_subtype_val.dist continuous_const).measurable).pow_const d).inv
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((eps1 d) ^ d)⁻¹ ?_
      filter_upwards [ae_restrict_mem hAnn_meas] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (cfg.dR_nonneg _ _) d))]
      exact inv_anti₀ (pow_pos heps_pos d) (pow_le_pow_left₀ heps_pos.le hw.1 d)
    have hmono : ∫ w in Omega, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d) ≤
        ∫ w in Ann, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d) :=
      setIntegral_mono_set hAnn_int
        (ae_of_all _ fun w => inv_nonneg.mpr (pow_nonneg (cfg.dR_nonneg _ _) d))
        (Eventually.of_forall hOm_sub)
    have heps_rhi : eps1 d ≤ r_hi := le_min (by linarith [cfg.h2R_ge1]) (by nlinarith)
    have hcont_rad : ContinuousOn (fun u : ℝ => (u ^ d)⁻¹ * cfg.Vdens u) (Icc (eps1 d) r_hi) :=
      (ContinuousOn.inv₀ (continuous_pow d).continuousOn
        fun u hu => pow_ne_zero d (by linarith [hu.1])).mul cfg.continuous_Vdens.continuousOn
    have hrad := integral_rescaled_annulus cfg.hd cfg.hR_pos (cfg.x i)
      heps_pos.le heps_rhi (min_le_left _ _)
      (f := fun u : ℝ => (u ^ d)⁻¹) ((measurable_id.pow_const d).inv)
      (fun u hu => inv_nonneg.mpr (pow_nonneg (heps_pos.le.trans hu.1) d))
      (hcont_rad.intervalIntegrable_of_Icc heps_rhi)
    have hAnn_eq : ∫ w in Ann, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d) =
        (∫ u in (eps1 d)..r_hi, (u ^ d)⁻¹ * cfg.Vdens u) / cfg.V (2 * cfg.R) := by
      unfold dR Ann Vdens V; exact hrad
    have hinv_int : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (eps1 d) r_hi :=
      (ContinuousOn.inv₀ continuousOn_id fun u hu => by
        show u ≠ 0; linarith [hu.1]).intervalIntegrable_of_Icc heps_rhi
    have hint_le : ∫ u in (eps1 d)..r_hi, (u ^ d)⁻¹ * cfg.Vdens u ≤ Real.log ((H + 1) * t / eps1 d) := by
      have h1 : ∫ u in (eps1 d)..r_hi, (u ^ d)⁻¹ * cfg.Vdens u ≤ ∫ u in (eps1 d)..r_hi, u⁻¹ := by
        refine intervalIntegral.integral_mono_on heps_rhi
          (hcont_rad.intervalIntegrable_of_Icc heps_rhi) hinv_int fun u hu => ?_
        have hupos : 0 < u := lt_of_lt_of_le heps_pos hu.1
        have hVd := cfg.Vdens_le_pow hupos.le (hu.2.trans (min_le_left _ _))
        calc
          (u ^ d)⁻¹ * cfg.Vdens u ≤ (u ^ d)⁻¹ * u ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hVd (by positivity)
          _ = u⁻¹ := by
            have hud : u ^ d = u ^ (d - 1) * u := by
              rw [← pow_succ, Nat.sub_add_cancel (by have := cfg.hd; omega)]
            rw [hud]
            have hu1n : u ^ (d - 1) ≠ 0 := pow_ne_zero _ hupos.ne'
            field_simp
      rw [integral_inv_of_pos heps_pos (lt_of_lt_of_le heps_pos heps_rhi)] at h1
      have hlog_le : Real.log (r_hi / eps1 d) ≤ Real.log ((H + 1) * t / eps1 d) :=
        Real.log_le_log (div_pos (lt_of_lt_of_le heps_pos heps_rhi) heps_pos)
          (div_le_div_of_nonneg_right (min_le_right _ _) heps_pos.le)
      exact h1.trans hlog_le
    have hlog_CH : Real.log ((H + 1) * t / eps1 d) ≤ CH d * Real.log t := by
      have hrew : (H + 1) * t / eps1 d = ((H + 1) / eps1 d) * t := by ring
      rw [hrew, Real.log_mul (by positivity) (by linarith)]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      have hlog_pos : 0 ≤ Real.log ((H + 1) / eps1 d) := Real.log_nonneg (by
        rw [one_le_div heps_pos]; linarith)
      have hdiv_le : Real.log ((H + 1) / eps1 d) ≤
          Real.log ((H + 1) / eps1 d) / Real.log 2 * Real.log t := by
        have h1 : 1 ≤ Real.log t / Real.log 2 := (one_le_div hlog2).mpr hlogt
        calc
          Real.log ((H + 1) / eps1 d) = Real.log ((H + 1) / eps1 d) * 1 := (mul_one _).symm
          _ ≤ Real.log ((H + 1) / eps1 d) * (Real.log t / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 hlog_pos
          _ = Real.log ((H + 1) / eps1 d) / Real.log 2 * Real.log t := by ring
      unfold CH; linarith
    calc
      ∫ w in Omega, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d)
          ≤ (∫ u in (eps1 d)..r_hi, (u ^ d)⁻¹ * cfg.Vdens u) / cfg.V (2 * cfg.R) := by
            rw [← hAnn_eq]; exact hmono
      _ ≤ CH d * Real.log t / cfg.V (2 * cfg.R) :=
            div_le_div_of_nonneg_right (hint_le.trans hlog_CH) cfg.V_two_R_pos.le
  -- Step 6: Combine lower and upper bounds and solve for m z (H * t)
  have hS_Ht_card : (S_Ht.card : ℝ) ≤ cfg.cntClosed z (H * t) := by
    have hsub : S_Ht ⊆ Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ H * t) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩
    unfold cntClosed
    exact_mod_cast Finset.card_le_card hsub
  have hV_Ht_le : cfg.V (H * t) ≤ (H * t) ^ d / (d : ℝ) :=
    Vvol_le_pow_div cfg.hd cfg.hR_pos (by positivity) hHtR
  have hV_Ht_pos : 0 < cfg.V (H * t) := Vvol_pos cfg.hd cfg.hR_pos (by positivity) hHtR
  have hcnt_le : cfg.cntClosed z (H * t) ≤ cfg.m z (H * t) * ((H * t) ^ d / (d : ℝ)) := by
    have heq : cfg.cntClosed z (H * t) = cfg.m z (H * t) * cfg.V (H * t) := by
      unfold m; exact (div_mul_cancel₀ _ hV_Ht_pos.ne').symm
    rw [heq]
    exact mul_le_mul_of_nonneg_left hV_Ht_le (div_nonneg (Nat.cast_nonneg _) hV_Ht_pos.le)
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hchain : (cA d / 4) * t ^ d / cfg.V (2 * cfg.R) ≤
      (cfg.m z (H * t) * ((H * t) ^ d / (d : ℝ))) * (CH d * Real.log t / cfg.V (2 * cfg.R)) := by
    calc
      (cA d / 4) * t ^ d / cfg.V (2 * cfg.R)
          = (1 / 2 : ℝ) * ((cA d / 2) * t ^ d / cfg.V (2 * cfg.R)) := by ring
      _ ≤ (1 / 2 : ℝ) * (sigma d).real Omega := mul_le_mul_of_nonneg_left hOm_vol (by norm_num)
      _ ≤ ∑ i ∈ S_Ht, ∫ w in Omega, (cfg.dR w (cfg.x i) ^ d)⁻¹ ∂(sigma d) := hint_sum
      _ ≤ ∑ _i ∈ S_Ht, (CH d * Real.log t / cfg.V (2 * cfg.R)) := Finset.sum_le_sum hterm_upper
      _ = (S_Ht.card : ℝ) * (CH d * Real.log t / cfg.V (2 * cfg.R)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cfg.m z (H * t) * ((H * t) ^ d / (d : ℝ))) * (CH d * Real.log t / cfg.V (2 * cfg.R)) :=
          mul_le_mul_of_nonneg_right (hS_Ht_card.trans hcnt_le)
            (div_nonneg (mul_nonneg (CH_pos cfg.hd).le hlogt_pos.le) cfg.V_two_R_pos.le)
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right cfg.V_two_R_pos, mul_pow] at hchain
  have htd_pos : 0 < t ^ d := pow_pos (by linarith) d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
  have hCH_pos : 0 < CH d := CH_pos cfg.hd
  unfold cH
  rw [div_le_iff₀ hlogt_pos]
  have hcancel : (cA d / 4) * t ^ d ≤
      (cfg.m z (H * t) * Real.log t * (H ^ d * CH d / (d : ℝ))) * t ^ d := by
    linarith [show cfg.m z (H * t) * (H ^ d * t ^ d / (d : ℝ)) * (CH d * Real.log t) =
      (cfg.m z (H * t) * Real.log t * (H ^ d * CH d / (d : ℝ))) * t ^ d by ring]
  have hcancel' := le_of_mul_le_mul_right hcancel htd_pos
  have hden_pos : 0 < 4 * H ^ d * CH d := by positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hcancel' (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ))
  have hL : cA d / 4 * (4 * (d : ℝ)) = (d : ℝ) * cA d := by ring
  have hR : cfg.m z (H * t) * Real.log t * (H ^ d * CH d / (d : ℝ)) * (4 * (d : ℝ)) =
      cfg.m z (H * t) * Real.log t * (4 * H ^ d * CH d) := by
    have hdn : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp
  linarith

lemma integral_inv_mul_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ u in a..b, (u * Real.log u)⁻¹ = Real.log (Real.log b / Real.log a) := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun s : ℝ => Real.log (Real.log s)) ((u * Real.log u)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := lt_of_lt_of_le ha hu.1
    have hupos : 0 < u := by linarith
    have hlogpos : 0 < Real.log u := Real.log_pos hu1
    have h1 := (Real.hasDerivAt_log hupos.ne').log hlogpos.ne'
    convert h1 using 1
    rw [div_eq_mul_inv, mul_inv, mul_comm]
  have hcont : ContinuousOn (fun u : ℝ => (u * Real.log u)⁻¹) (Icc a b) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_id.mul
        (ContinuousOn.log continuousOn_id fun u hu => by show u ≠ 0; linarith [hu.1])
    · intro u hu
      exact mul_ne_zero (by linarith [hu.1]) (Real.log_pos (lt_of_lt_of_le ha hu.1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab),
    ← Real.log_div (Real.log_pos (lt_of_lt_of_le ha hab)).ne' (Real.log_pos ha).ne']

/-- **Forced Density Lower Bound**: whenever `T0 d ≤ 2 * R`, `rhoR ≥ cRho d > 0`. -/
theorem rhoR_ge_cRho (hR_big : T0 d ≤ 2 * cfg.R) : cRho d ≤ cfg.rhoR := by
  obtain ⟨i0, j0, hij, hclose⟩ := cfg.hclose
  set z := cfg.x i0
  set H := Hconst d
  have hH2 : 2 ≤ H := Hconst_ge_two d
  have h2H_gt1 : 1 < 2 * H := by linarith
  have h2H_lt_T0 : 2 * H < T0 d := T0_gt_two_H
  have hlogT0_pos : 0 < Real.log (T0 d) := Real.log_pos (by linarith)
  have hcont_lo : ContinuousOn (fun u : ℝ => cH d * (u * Real.log u)⁻¹) (Icc (2 * H) (T0 d)) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_)
    · exact continuousOn_id.mul
        (ContinuousOn.log continuousOn_id fun u hu => by show u ≠ 0; linarith [hu.1])
    · intro u hu
      exact mul_ne_zero (by linarith [hu.1]) (Real.log_pos (by linarith [hu.1])).ne'
  have hint_lo : IntervalIntegrable (fun u : ℝ => cH d * (u * Real.log u)⁻¹)
      volume (2 * H) (T0 d) := hcont_lo.intervalIntegrable_of_Icc h2H_lt_T0.le
  have hint_m_tail := cfg.intervalIntegrable_m_div z (by linarith) h2H_lt_T0.le hR_big
  have hint_m_head := cfg.intervalIntegrable_m_div z le_rfl (by linarith) (h2H_lt_T0.le.trans hR_big)
  have hmono : cH d * Real.log (Real.log (T0 d) / Real.log (2 * H)) ≤ cfg.Bfun z (T0 d) := by
    have h1 : cH d * Real.log (Real.log (T0 d) / Real.log (2 * H)) =
        ∫ u in (2 * H)..(T0 d), cH d * (u * Real.log u)⁻¹ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_mul_log h2H_gt1 h2H_lt_T0.le]
    have h2 : ∫ u in (2 * H)..(T0 d), cH d * (u * Real.log u)⁻¹ ≤
        ∫ u in (2 * H)..(T0 d), cfg.m z u / u := by
      refine intervalIntegral.integral_mono_on h2H_lt_T0.le hint_lo hint_m_tail fun u hu => ?_
      have hupos : 0 < u := by linarith [hu.1]
      have hlog_u : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
      have ht2 : 2 ≤ u / H := (le_div_iff₀ (by linarith : 0 < H)).mpr (by linarith [hu.1])
      have hHt : H * (u / H) = u := mul_div_cancel₀ u (by linarith)
      have hm_lo := cfg.m_lower_at_closest hij hclose ht2 (by rw [hHt]; exact hu.2.trans hR_big)
      rw [hHt] at hm_lo
      have hlog_cmp : Real.log (u / H) ≤ Real.log u :=
        Real.log_le_log (by linarith) (div_le_self hupos.le (by linarith))
      have hlog_uH_pos : 0 < Real.log (u / H) := Real.log_pos (by linarith)
      have hm_u : cH d / Real.log u ≤ cfg.m z u :=
        (div_le_div_of_nonneg_left (cH_pos cfg.hd).le hlog_uH_pos hlog_cmp).trans hm_lo
      calc
        cH d * (u * Real.log u)⁻¹ = (cH d / Real.log u) / u := by
          rw [mul_inv, div_div, div_eq_mul_inv]; ring
        _ ≤ cfg.m z u / u := div_le_div_of_nonneg_right hm_u hupos.le
    have hhead_nn : 0 ≤ ∫ u in (1 : ℝ)..(2 * H), cfg.m z u / u := by
      refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
      have hu0 : 0 < u := by linarith [hu.1]
      exact div_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Vvol_pos cfg.hd cfg.hR_pos hu0 (hu.2.trans (h2H_lt_T0.le.trans hR_big))).le) hu0.le
    have hsplit : cfg.Bfun z (T0 d) =
        (∫ u in (1 : ℝ)..(2 * H), cfg.m z u / u) + ∫ u in (2 * H)..(T0 d), cfg.m z u / u := by
      unfold Bfun
      exact (intervalIntegral.integral_add_adjacent_intervals hint_m_head hint_m_tail).symm
    linarith
  have hb_up : cfg.Bfun z (T0 d) ≤ cfg.rhoR * Real.log (T0 d) + Clog d := by
    have h := (abs_le.mp (cfg.bfun_and_m_close_rhoR z (by linarith) hR_big).1).2
    unfold bfun at h
    have hmul := mul_le_mul_of_nonneg_right h hlogT0_pos.le
    have hL : (cfg.Bfun z (T0 d) / Real.log (T0 d) - cfg.rhoR) * Real.log (T0 d) =
        cfg.Bfun z (T0 d) - cfg.rhoR * Real.log (T0 d) := by
      rw [sub_mul, div_mul_cancel₀ _ hlogT0_pos.ne']
    have hR : Clog d / Real.log (T0 d) * Real.log (T0 d) = Clog d :=
      div_mul_cancel₀ _ hlogT0_pos.ne'
    linarith
  have hT0_lb := T0_log_bound cfg.hd
  have h1 : 1 ≤ cfg.rhoR * Real.log (T0 d) := by linarith
  unfold cRho
  exact (inv_le_iff_one_le_mul₀ hlogT0_pos).mpr (by linarith)

end RescaledCfg

open RescaledCfg

/-! ### Part 7: Final Constants and Assembly of `GeoLogarithmicCriticalCount` -/

def cSep (d : ℕ) : ℝ := (cRho d * Afunc d 2) ^ ((1 : ℝ) / (d : ℝ))
def CSep (d : ℕ) : ℝ := (C0 d * Afunc d 2) ^ ((1 : ℝ) / (d : ℝ))
def tCov (d : ℕ) : ℝ := max 2 (Real.exp (4 * Clog d / cRho d))
def N0 (d : ℕ) : ℝ := C0 d * (R0 d) ^ d * Afunc d 2

def cFinal (d : ℕ) : ℝ := min (cSep d) (R0 d)⁻¹

def C_small (d : ℕ) : ℝ :=
  max (2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ)))
    (2 * N0 d * Real.log (2 + 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ))) / (cA d / Afunc d 2))

def C_disc_large (d : ℕ) : ℝ :=
  (2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) / cRho d *
    (1 + Real.log (1 + CSep d) / Real.log 2)

def C_disc_short (d : ℕ) : ℝ :=
  (C1 d * (3 : ℝ) ^ d + C0 d * (2 : ℝ) ^ d / (d : ℝ)) *
    Real.log (2 + 2 * CSep d) / (cA d / Afunc d 2)

def CFinal (d : ℕ) : ℝ :=
  max (max (C_small d) (tCov d * CSep d)) (max (C_disc_large d) (C_disc_short d))

lemma cFinal_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cFinal d := by
  unfold cFinal cSep
  have hA2 : 0 < Afunc d 2 := Afunc_pos hd (by norm_num) le_rfl
  have hR0 : 0 < R0 d := by linarith [R0_ge_two d]
  have hcR : 0 < cRho d := cRho_pos
  exact lt_min (Real.rpow_pos_of_pos (mul_pos hcR hA2) _) (inv_pos.mpr hR0)

lemma CFinal_pos {d : ℕ} (hd : 2 ≤ d) : 0 < CFinal d := by
  unfold CFinal
  have ht : 0 < tCov d := by unfold tCov; linarith [le_max_left (2 : ℝ) (Real.exp (4 * Clog d / cRho d))]
  have hCS : 0 < CSep d := by
    unfold CSep
    exact Real.rpow_pos_of_pos (mul_pos (C0_pos hd) (Afunc_pos hd (by norm_num) le_rfl)) _
  exact lt_of_lt_of_le (mul_pos ht hCS) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- One-point variation inequality derived from global minimality of the critical Riesz energy. -/
lemma best_one_point_move {d N : ℕ}
    (x : Fin N → (Fin (d + 1) → ℝ))
    (hsph : ∀ i, ∑ k : Fin (d + 1), (x i k) ^ 2 = 1)
    (hinj : Function.Injective x)
    (hbest : ∀ y : Fin N → (Fin (d + 1) → ℝ),
      ((∀ i, ∑ k : Fin (d + 1), (y i k) ^ 2 = 1) ∧ Function.Injective y) →
      (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else (Real.sqrt (∑ k, (x i k - x j k) ^ 2)) ^ (-(d : ℝ))) ≤
      (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else (Real.sqrt (∑ k, (y i k - y j k) ^ 2)) ^ (-(d : ℝ))))
    (i : Fin N) (w : S d) (hw : ∀ j : Fin N, j ≠ i → w.1 ≠ toE (x j)) :
    ∑ j ∈ Finset.univ.erase i, (dist (toE (x i)) (toE (x j)) ^ d)⁻¹ ≤
      ∑ j ∈ Finset.univ.erase i, (dist w.1 (toE (x j)) ^ d)⁻¹ := by
  let y : Fin N → (Fin (d + 1) → ℝ) := fun j => if j = i then WithLp.ofLp w.1 else x j
  have hy_sph : ∀ j, ∑ k : Fin (d + 1), (y j k) ^ 2 = 1 := by
    intro j
    by_cases hji : j = i
    · simp only [y, hji, ite_true]
      exact (norm_toE_eq_one_iff (WithLp.ofLp w.1)).mp
        (by change ‖w.1‖ = 1; exact mem_sphere_zero_iff_norm.mp w.2)
    · simp only [y, hji, ite_false]
      exact hsph j
  have hy_inj : Function.Injective y := by
    intro j1 j2 heq
    by_cases h1 : j1 = i <;> by_cases h2 : j2 = i
    · exact h1.trans h2.symm
    · simp only [y, h1, h2, ite_true, ite_false] at heq
      exfalso
      apply hw j2 h2
      have h' := congrArg (WithLp.toLp 2) heq
      simp only [toE] at h' ⊢
      exact h'
    · simp only [y, h1, h2, ite_true, ite_false] at heq
      exfalso
      apply hw j1 h1
      simpa [toE] using congrArg (WithLp.toLp 2) heq.symm
    · simp only [y, h1, h2, ite_false] at heq
      exact hinj heq
  have hcost := hbest y ⟨hy_sph, hy_inj⟩
  have hker : ∀ u v : Fin (d + 1) → ℝ,
      (Real.sqrt (∑ k, (u k - v k) ^ 2)) ^ (-(d : ℝ)) = (dist (toE u) (toE v) ^ d)⁻¹ := by
    intro u v
    rw [← dist_toE_eq_chord, Real.rpow_neg dist_nonneg, Real.rpow_natCast]
  let fy : Fin N → Fin N → ℝ := fun a b =>
    if a = b then 0 else (Real.sqrt (∑ k, (y a k - y b k) ^ 2)) ^ (-(d : ℝ))
  let fx : Fin N → Fin N → ℝ := fun a b =>
    if a = b then 0 else (Real.sqrt (∑ k, (x a k - x b k) ^ 2)) ^ (-(d : ℝ))
  have hsym_y : ∀ a b, fy a b = fy b a := by
    intro a b
    by_cases hab : a = b
    · simp [fy, hab]
    · simp only [fy, hab, Ne.symm hab, ite_false]
      congr 2; refine Finset.sum_congr rfl fun k _ => by ring
  have hsym_x : ∀ a b, fx a b = fx b a := by
    intro a b
    by_cases hab : a = b
    · simp [fx, hab]
    · simp only [fx, hab, Ne.symm hab, ite_false]
      congr 2; refine Finset.sum_congr rfl fun k _ => by ring
  have hsplit : ∀ f : Fin N → Fin N → ℝ, (∀ a b, f a b = f b a) → (f i i = 0) →
      (∑ a : Fin N, ∑ b : Fin N, f a b) =
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, f a b) +
        2 * ∑ j ∈ Finset.univ.erase i, f i j := by
    intro f hsym hii
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrow : ∑ b : Fin N, f i b = ∑ j ∈ Finset.univ.erase i, f i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hii, zero_add]
    have hcol : ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N, f a b =
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, f a b) +
        ∑ a ∈ Finset.univ.erase i, f a i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
    have hcol2 : ∑ a ∈ Finset.univ.erase i, f a i = ∑ j ∈ Finset.univ.erase i, f i j :=
      Finset.sum_congr rfl fun a _ => hsym a i
    rw [hrow, hcol, hcol2]
    ring
  have hsame : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, fy a b =
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, fx a b := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha' : a ≠ i := (Finset.mem_erase.mp ha).1
    have hb' : b ≠ i := (Finset.mem_erase.mp hb).1
    simp [fy, fx, y, ha', hb']
  have hy_row : ∑ j ∈ Finset.univ.erase i, fy i j =
      ∑ j ∈ Finset.univ.erase i, (dist w.1 (toE (x j)) ^ d)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [fy, Ne.symm hji, ite_false, y, ite_true, hji]
    rw [hker]
    rfl
  have hx_row : ∑ j ∈ Finset.univ.erase i, fx i j =
      ∑ j ∈ Finset.univ.erase i, (dist (toE (x i)) (toE (x j)) ^ d)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [fx, Ne.symm hji, ite_false]
    rw [hker]
  have hsy := hsplit fy hsym_y (by simp [fy])
  have hsx := hsplit fx hsym_x (by simp [fx])
  change (∑ a, ∑ b, fx a b) ≤ (∑ a, ∑ b, fy a b) at hcost
  linarith

/-- Existence of a `RescaledCfg` matching a global minimizer `x`. -/
lemma exists_rescaledCfg {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → (Fin (d + 1) → ℝ))
    (hsph : ∀ i, ∑ k : Fin (d + 1), (x i k) ^ 2 = 1)
    (hinj : Function.Injective x)
    (hbest : ∀ y : Fin N → (Fin (d + 1) → ℝ),
      ((∀ i, ∑ k : Fin (d + 1), (y i k) ^ 2 = 1) ∧ Function.Injective y) →
      (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else (Real.sqrt (∑ k, (x i k - x j k) ^ 2)) ^ (-(d : ℝ))) ≤
      (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else (Real.sqrt (∑ k, (y i k - y j k) ^ 2)) ^ (-(d : ℝ)))) :
    ∃ cfg : RescaledCfg d N, ∀ i : Fin N, (cfg.x i).1 = toE (x i) := by
  classical
  let xs : Fin N → S d := fun i => ⟨toE (x i), by
    rw [mem_sphere_zero_iff_norm, norm_toE_eq_one_iff]; exact hsph i⟩
  have hxs_inj : Function.Injective xs := by
    intro i j hij
    apply hinj
    exact WithLp.toLp_injective 2 (congrArg Subtype.val hij)
  let off : Finset (Fin N × Fin N) := Finset.univ.offDiag
  have hoff_ne : off.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨p0, hp0_mem, hp0_min⟩ :=
    Finset.exists_min_image off (fun p => dist (xs p.1).1 (xs p.2).1) hoff_ne
  set δ : ℝ := dist (xs p0.1).1 (xs p0.2).1
  have hp0_ne : p0.1 ≠ p0.2 := (Finset.mem_offDiag.mp hp0_mem).2.2
  have hδ_pos : 0 < δ := dist_pos.mpr (fun h => hp0_ne (hxs_inj (Subtype.ext h)))
  have hδ_le2 : δ ≤ 2 := sphere_dist_le_two (xs p0.1) (xs p0.2)
  have hδ_le : ∀ i j : Fin N, i ≠ j → δ ≤ dist (xs i).1 (xs j).1 := fun i j hij =>
    hp0_min (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩)
  refine ⟨{
    hd := hd
    hN := hN
    x := xs
    R := δ⁻¹
    hR_half := by
      rw [le_inv_comm₀ (by norm_num) hδ_pos]
      linarith
    hsep := fun i j hij => by
      rw [inv_mul_eq_div, one_le_div hδ_pos]
      exact hδ_le i j hij
    hclose := ⟨p0.1, p0.2, hp0_ne, inv_mul_cancel₀ hδ_pos.ne'⟩
    hmin := fun i w hw => by
      have hbase := best_one_point_move x hsph hinj hbest i w
        (fun j hji heq => hw j hji (Subtype.ext heq))
      have hscale : ∀ u : S d,
          ∑ j ∈ Finset.univ.erase i, ((δ⁻¹ * dist u.1 (xs j).1) ^ d)⁻¹ =
            δ ^ d * ∑ j ∈ Finset.univ.erase i, (dist u.1 (xs j).1 ^ d)⁻¹ := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, mul_inv, inv_pow, inv_inv]
      rw [hscale (xs i), hscale w]
      exact mul_le_mul_of_nonneg_left hbase (pow_nonneg hδ_pos.le d)
  }, fun _ => rfl⟩

theorem main_theorem : (by
  classical
  exact (∀ d : ℕ, 2 ≤ d → let s := (d:ℝ)

let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y

let A := fun r : ℝ => ∫ t in (0:ℝ)..r, t^(d-1)*(1-t^2/4)^(((d:ℝ)-2)/2)
let cnt := fun (N : ℕ) (x : Fin N → X) z r (closed : Bool) =>
 ((Finset.univ.filter (fun i => if closed then chord z (x i) ≤ r else chord z (x i) < r)).card:ℝ)
let expected := fun (N : ℕ) (r : ℝ) => (N:ℝ)*A r/A 2
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 
∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →
(
(∀ i j, i ≠ j → c*h N ≤ chord (x i) (x j)) ∧
(∀ z, sphere z → ∃ i, chord z (x i) ≤ C*h N)
) ∧
∀ z r closed, sphere z → h N ≤ r → r ≤ 2 →
 |cnt N x z r closed-expected N r| ≤ C*expected N r/Real.log (2+r/h N))) := by
  classical
  intro d hd
  dsimp only
  refine ⟨cFinal d, CFinal d, cFinal_pos hd, CFinal_pos hd, ?_⟩
  intro N hN x hx
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA2_pos : 0 < Afunc d 2 := Afunc_pos hd (by norm_num) le_rfl
  have hsph : ∀ i, ∑ k : Fin (d + 1), (x i k) ^ 2 = 1 := hx.1.1
  have hinj : Function.Injective x := hx.1.2 (Nat.cast_nonneg d)
  have hbest_simpl : ∀ y : Fin N → (Fin (d + 1) → ℝ),
      ((∀ i, ∑ k : Fin (d + 1), (y i k) ^ 2 = 1) ∧ Function.Injective y) →
      (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else (Real.sqrt (∑ k, (x i k - x j k) ^ 2)) ^ (-(d : ℝ))) ≤
      (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else (Real.sqrt (∑ k, (y i k - y j k) ^ 2)) ^ (-(d : ℝ))) := by
    intro y hy
    have h := hx.2 y ⟨hy.1, fun _ => hy.2⟩
    simpa only [hd_pos, ite_true] using h
  obtain ⟨cfg, hxs_eq⟩ := exists_rescaledCfg hd hN x hsph hinj hbest_simpl
  have hR_pos : 0 < cfg.R := cfg.hR_pos
  set δ := cfg.R⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hR_pos
  have hRδ : cfg.R * δ = 1 := mul_inv_cancel₀ hR_pos.ne'
  have hchord_eq : ∀ (z : Fin (d + 1) → ℝ) (i : Fin N),
      Real.sqrt (∑ k, (z k - x i k) ^ 2) = dist (toE z) (cfg.x i).1 := fun z i => by
    rw [hxs_eq i, ← dist_toE_eq_chord]
  have hsep_delta : ∀ i j : Fin N, i ≠ j → δ ≤ Real.sqrt (∑ k, (x i k - x j k) ^ 2) := by
    intro i j hij
    rw [hchord_eq (x i) j, ← hxs_eq i]
    have h1 := cfg.hsep i j hij
    exact (inv_le_iff_one_le_mul₀' hR_pos).mpr h1
  set hN_val : ℝ := (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
  have hh_pos : 0 < hN_val := Real.rpow_pos_of_pos hN_pos _
  have hh_le_one : hN_val ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hh_pow : hN_val ^ d = (N : ℝ)⁻¹ := by
    dsimp only [hN_val]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, neg_div, neg_mul,
      one_div_mul_cancel hd_pos.ne', Real.rpow_neg_one]
  have hN_hh_pow : (N : ℝ) * hN_val ^ d = 1 := by
    rw [hh_pow, mul_inv_cancel₀ hN_pos.ne']
  have hrho_eq : cfg.rhoR = (N : ℝ) * δ ^ d / Afunc d 2 := by
    unfold RescaledCfg.rhoR RescaledCfg.V
    rw [Vvol_two_R hR_pos, div_eq_div_iff (mul_ne_zero (pow_ne_zero d hR_pos.ne') hA2_pos.ne')
      hA2_pos.ne']
    dsimp only [δ]
    rw [inv_pow]
    have hRdn : cfg.R ^ d ≠ 0 := pow_ne_zero d hR_pos.ne'
    field_simp
  have hrho_le : cfg.rhoR ≤ C0 d := cfg.rhoR_le
  -- Expected value lower bound for h N ≤ r ≤ 2
  have hexp_ge : ∀ r : ℝ, hN_val ≤ r → r ≤ 2 →
      cA d / Afunc d 2 ≤ (N : ℝ) * Afunc d r / Afunc d 2 := by
    intro r hr1 hr2
    have hA_ge : cA d * r ^ d ≤ Afunc d r := cA_mul_pow_le_Afunc hd (hh_pos.le.trans hr1) hr2
    have hr_pow : hN_val ^ d ≤ r ^ d := pow_le_pow_left₀ hh_pos.le hr1 d
    have hnum : cA d ≤ (N : ℝ) * Afunc d r := by
      calc
        cA d = (N : ℝ) * (cA d * hN_val ^ d) := by
          rw [← mul_assoc, mul_comm (N : ℝ) (cA d), mul_assoc, hN_hh_pow, mul_one]
        _ ≤ (N : ℝ) * (cA d * r ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_pow (cA_pos hd).le) hN_pos.le
        _ ≤ (N : ℝ) * Afunc d r := mul_le_mul_of_nonneg_left hA_ge hN_pos.le
    exact div_le_div_of_nonneg_right hnum hA2_pos.le
  -- Branch on cfg.R < R0 d vs R0 d ≤ cfg.R
  by_cases hR_case : cfg.R < R0 d
  · -- Small R branch: N ≤ N0 d, all three bounds are immediate
    have hR0_pos : 0 < R0 d := by linarith [R0_ge_two d]
    have hN_le : (N : ℝ) ≤ N0 d := by
      have hV2R : cfg.V (2 * cfg.R) = cfg.R ^ d * Afunc d 2 := Vvol_two_R hR_pos
      have h1 : (N : ℝ) ≤ C0 d * cfg.V (2 * cfg.R) :=
        (div_le_iff₀ cfg.V_two_R_pos).mp hrho_le
      rw [hV2R] at h1
      have hRpow : cfg.R ^ d ≤ (R0 d) ^ d := pow_le_pow_left₀ hR_pos.le hR_case.le d
      unfold N0
      calc
        (N : ℝ) ≤ C0 d * (cfg.R ^ d * Afunc d 2) := h1
        _ ≤ C0 d * ((R0 d) ^ d * Afunc d 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRpow hA2_pos.le) (C0_pos hd).le
        _ = C0 d * (R0 d) ^ d * Afunc d 2 := by ring
    have hN0_pos : 0 < N0 d := lt_of_lt_of_le hN_pos hN_le
    have hh_ge : ((N0 d) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ ≤ hN_val := by
      dsimp only [hN_val]
      rw [neg_div, Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
        (Real.rpow_le_rpow hN_pos.le hN_le (by positivity))
    have hCS_le : C_small d ≤ CFinal d := le_trans (le_max_left _ _) (le_max_left _ _)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- Separation
      intro i j hij
      calc
        cFinal d * hN_val ≤ (R0 d)⁻¹ * hN_val :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hh_pos.le
        _ ≤ (R0 d)⁻¹ * 1 := mul_le_mul_of_nonneg_left hh_le_one (inv_nonneg.mpr hR0_pos.le)
        _ = (R0 d)⁻¹ := mul_one _
        _ ≤ δ := inv_anti₀ hR_pos hR_case.le
        _ ≤ Real.sqrt (∑ k, (x i k - x j k) ^ 2) := hsep_delta i j hij
    · -- Covering
      intro z hz
      let zs : S d := ⟨toE z, by rw [mem_sphere_zero_iff_norm, norm_toE_eq_one_iff]; exact hz⟩
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [hchord_eq z ⟨0, by omega⟩]
      have h2 : dist zs.1 (cfg.x ⟨0, by omega⟩).1 ≤ 2 := sphere_dist_le_two zs (cfg.x ⟨0, by omega⟩)
      have hC1 : 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ)) ≤ CFinal d :=
        le_trans (le_max_left _ _) hCS_le
      calc
        dist (toE z) (cfg.x ⟨0, by omega⟩).1 ≤ 2 := h2
        _ = (2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ))) * ((N0 d) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
            have hne : (N0 d) ^ ((1 : ℝ) / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hN0_pos _).ne'
            field_simp
        _ ≤ CFinal d * hN_val :=
            mul_le_mul hC1 hh_ge (inv_nonneg.mpr (Real.rpow_pos_of_pos hN0_pos _).le)
              (CFinal_pos hd).le
    · -- Discrepancy
      intro z r closed hz hr1 hr2
      have hcnt_le_N :
          ((Finset.univ.filter (fun i : Fin N =>
            if closed then Real.sqrt (∑ k, (z k - x i k) ^ 2) ≤ r
            else Real.sqrt (∑ k, (z k - x i k) ^ 2) < r)).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hexp_le_N : (N : ℝ) * Afunc d r / Afunc d 2 ≤ (N : ℝ) := by
        have hAr : Afunc d r ≤ Afunc d 2 := Afunc_mono hd (hh_pos.le.trans hr1) hr2 le_rfl
        rw [div_le_iff₀ hA2_pos]
        exact mul_le_mul_of_nonneg_left hAr hN_pos.le
      have hexp_nn : 0 ≤ (N : ℝ) * Afunc d r / Afunc d 2 :=
        div_nonneg (mul_nonneg hN_pos.le (Afunc_pos hd (lt_of_lt_of_le hh_pos hr1) hr2).le) hA2_pos.le
      have habs_le :
          |((Finset.univ.filter (fun i : Fin N =>
              if closed then Real.sqrt (∑ k, (z k - x i k) ^ 2) ≤ r
              else Real.sqrt (∑ k, (z k - x i k) ^ 2) < r)).card : ℝ) -
            (N : ℝ) * Afunc d r / Afunc d 2| ≤ 2 * N0 d := by
        rw [abs_le]
        have hcnt_nn : (0 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin N =>
            if closed then Real.sqrt (∑ k, (z k - x i k) ^ 2) ≤ r
            else Real.sqrt (∑ k, (z k - x i k) ^ 2) < r)).card : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      have hr_div_le : r / hN_val ≤ 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ)) := by
        calc
          r / hN_val ≤ 2 / ((N0 d) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ :=
            div_le_div₀ (by norm_num) hr2 (inv_pos.mpr (Real.rpow_pos_of_pos hN0_pos _)) hh_ge
          _ = 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [div_inv_eq_mul]
      have harg_pos : 0 < 2 + r / hN_val := by
        have : 0 < r / hN_val := div_pos (lt_of_lt_of_le hh_pos hr1) hh_pos
        linarith
      have hlog_pos : 0 < Real.log (2 + r / hN_val) :=
        Real.log_pos (by have : 0 < r / hN_val := div_pos (lt_of_lt_of_le hh_pos hr1) hh_pos; linarith)
      have hlog_le : Real.log (2 + r / hN_val) ≤
          Real.log (2 + 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ))) :=
        Real.log_le_log harg_pos (by linarith)
      have hC2 : 2 * N0 d * Real.log (2 + 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ))) / (cA d / Afunc d 2) ≤
          CFinal d := le_trans (le_max_right _ _) hCS_le
      have hexp_lb := hexp_ge r hr1 hr2
      have hcAA_pos : 0 < cA d / Afunc d 2 := div_pos (cA_pos hd) hA2_pos
      have hstep : 2 * N0 d ≤
          CFinal d * ((N : ℝ) * Afunc d r / Afunc d 2) / Real.log (2 + r / hN_val) := by
        rw [le_div_iff₀ hlog_pos]
        calc
          2 * N0 d * Real.log (2 + r / hN_val)
              ≤ 2 * N0 d * Real.log (2 + 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (2 * N0 d * Real.log (2 + 2 * (N0 d) ^ ((1 : ℝ) / (d : ℝ))) / (cA d / Afunc d 2)) *
                (cA d / Afunc d 2) := (div_mul_cancel₀ _ hcAA_pos.ne').symm
          _ ≤ CFinal d * ((N : ℝ) * Afunc d r / Afunc d 2) :=
                mul_le_mul hC2 hexp_lb hcAA_pos.le (CFinal_pos hd).le
      exact habs_le.trans hstep
  · -- Large R branch: R0 d ≤ cfg.R, so T0 d ≤ 2 * cfg.R and cRho d ≤ cfg.rhoR ≤ C0 d!
    have hR_ge : R0 d ≤ cfg.R := not_lt.mp hR_case
    have hT0_le : T0 d ≤ 2 * cfg.R := by
      have : T0 d / 2 ≤ R0 d := le_max_right _ _
      linarith
    have hrho_ge : cRho d ≤ cfg.rhoR := cfg.rhoR_ge_cRho hT0_le
    have hδ_ratio_pow : (δ / hN_val) ^ d = cfg.rhoR * Afunc d 2 := by
      rw [div_pow, hh_pow, div_inv_eq_mul, hrho_eq, mul_comm (δ ^ d) (N : ℝ),
        div_mul_cancel₀ _ hA2_pos.ne']
    have hδ_ge : cSep d * hN_val ≤ δ := by
      rw [← le_div_iff₀ hh_pos]
      unfold cSep
      have hbase_le : cRho d * Afunc d 2 ≤ (δ / hN_val) ^ d := by
        rw [hδ_ratio_pow]
        exact mul_le_mul_of_nonneg_right hrho_ge hA2_pos.le
      calc
        (cRho d * Afunc d 2) ^ ((1 : ℝ) / (d : ℝ))
            ≤ ((δ / hN_val) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (mul_nonneg cRho_pos.le hA2_pos.le) hbase_le (by positivity)
        _ = δ / hN_val := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ_pos.le hh_pos.le),
                mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    have hδ_le : δ ≤ CSep d * hN_val := by
      rw [← div_le_iff₀ hh_pos]
      unfold CSep
      have hbase_le : (δ / hN_val) ^ d ≤ C0 d * Afunc d 2 := by
        rw [hδ_ratio_pow]
        exact mul_le_mul_of_nonneg_right hrho_le hA2_pos.le
      calc
        δ / hN_val = ((δ / hN_val) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ_pos.le hh_pos.le),
                mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ ≤ (C0 d * Afunc d 2) ^ ((1 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg (div_nonneg hδ_pos.le hh_pos.le) d) hbase_le (by positivity)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- Separation
      intro i j hij
      calc
        cFinal d * hN_val ≤ cSep d * hN_val :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hh_pos.le
        _ ≤ δ := hδ_ge
        _ ≤ Real.sqrt (∑ k, (x i k - x j k) ^ 2) := hsep_delta i j hij
    · -- Covering
      intro z hz
      let zs : S d := ⟨toE z, by rw [mem_sphere_zero_iff_norm, norm_toE_eq_one_iff]; exact hz⟩
      have hCcov : tCov d * CSep d ≤ CFinal d := le_trans (le_max_right _ _) (le_max_left _ _)
      by_cases htc : tCov d ≤ 2 * cfg.R
      · have htc2 : 2 ≤ tCov d := le_max_left _ _
        have hlog_ge : 4 * Clog d / cRho d ≤ Real.log (tCov d) := by
          calc
            4 * Clog d / cRho d = Real.log (Real.exp (4 * Clog d / cRho d)) := (Real.log_exp _).symm
            _ ≤ Real.log (tCov d) := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
        have hlog_pos : 0 < Real.log (tCov d) := Real.log_pos (by linarith)
        have hm_close := (abs_le.mp (cfg.bfun_and_m_close_rhoR zs htc2 htc).2).1
        have h2C_le : 2 * Clog d / Real.log (tCov d) ≤ cRho d / 2 := by
          rw [div_le_iff₀ hlog_pos]
          have hmul := mul_le_mul_of_nonneg_left hlog_ge (by linarith [cRho_pos (d := d)] : (0 : ℝ) ≤ cRho d / 2)
          have hL : cRho d / 2 * (4 * Clog d / cRho d) = 2 * Clog d := by
            have hne : cRho d ≠ 0 := cRho_pos.ne'
            field_simp
            ring
          linarith
        have hm_pos : 0 < cfg.m zs (tCov d) := by linarith [cRho_pos (d := d)]
        have hVt_pos : 0 < cfg.V (tCov d) := Vvol_pos hd hR_pos (by linarith) htc
        have hcnt_pos : 0 < cfg.cntClosed zs (tCov d) := by
          unfold RescaledCfg.m at hm_pos
          exact (div_pos_iff_of_pos_right hVt_pos).mp hm_pos
        have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin N => cfg.dR zs (cfg.x i) ≤ tCov d)).card := by
          unfold RescaledCfg.cntClosed at hcnt_pos
          exact_mod_cast hcnt_pos
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
        have hi_le : cfg.dR zs (cfg.x i) ≤ tCov d := (Finset.mem_filter.mp hi).2
        refine ⟨i, ?_⟩
        rw [hchord_eq z i]
        have hdist : dist zs.1 (cfg.x i).1 ≤ tCov d * δ := by
          unfold RescaledCfg.dR at hi_le
          dsimp only [δ]
          rw [← div_eq_mul_inv, le_div_iff₀' hR_pos]
          exact hi_le
        calc
          dist (toE z) (cfg.x i).1 ≤ tCov d * δ := hdist
          _ ≤ tCov d * (CSep d * hN_val) := mul_le_mul_of_nonneg_left hδ_le (by linarith)
          _ = (tCov d * CSep d) * hN_val := by ring
          _ ≤ CFinal d * hN_val := mul_le_mul_of_nonneg_right hCcov hh_pos.le
      · have htc_gt : 2 * cfg.R < tCov d := not_le.mp htc
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hchord_eq z ⟨0, by omega⟩]
        calc
          dist (toE z) (cfg.x ⟨0, by omega⟩).1 ≤ 2 := sphere_dist_le_two zs (cfg.x ⟨0, by omega⟩)
          _ = (2 * cfg.R) * δ := by dsimp only [δ]; rw [mul_assoc, mul_inv_cancel₀ hR_pos.ne', mul_one]
          _ ≤ tCov d * δ := mul_le_mul_of_nonneg_right htc_gt.le hδ_pos.le
          _ ≤ tCov d * (CSep d * hN_val) := mul_le_mul_of_nonneg_left hδ_le (by linarith [le_max_left (2 : ℝ) (Real.exp (4 * Clog d / cRho d))])
          _ = (tCov d * CSep d) * hN_val := by ring
          _ ≤ CFinal d * hN_val := mul_le_mul_of_nonneg_right hCcov hh_pos.le
    · -- Discrepancy
      intro z r closed hz hr1 hr2
      let zs : S d := ⟨toE z, by rw [mem_sphere_zero_iff_norm, norm_toE_eq_one_iff]; exact hz⟩
      set t := cfg.R * r
      have ht_pos : 0 < t := mul_pos hR_pos (lt_of_lt_of_le hh_pos hr1)
      have ht_le_2R : t ≤ 2 * cfg.R := by dsimp only [t]; nlinarith
      have hcnt_eq :
          ((Finset.univ.filter (fun i : Fin N =>
            if closed then Real.sqrt (∑ k, (z k - x i k) ^ 2) ≤ r
            else Real.sqrt (∑ k, (z k - x i k) ^ 2) < r)).card : ℝ) =
          if closed then cfg.cntClosed zs t else cfg.cntOpen zs t := by
        cases closed
        · simp only [Bool.false_eq_true, ite_false]
          unfold RescaledCfg.cntOpen RescaledCfg.dR
          congr 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchord_eq z i]
          exact (mul_lt_mul_iff_right₀ hR_pos).symm
        · simp only [ite_true]
          unfold RescaledCfg.cntClosed RescaledCfg.dR
          congr 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchord_eq z i]
          exact (mul_le_mul_iff_right₀ hR_pos).symm
      have hexp_eq : (N : ℝ) * Afunc d r / Afunc d 2 = cfg.rhoR * cfg.V t := by
        unfold RescaledCfg.rhoR RescaledCfg.V
        rw [Vvol_two_R hR_pos]
        unfold Vvol
        have htR : t / cfg.R = r := mul_div_cancel_left₀ r hR_pos.ne'
        rw [htR]
        have hRdn : cfg.R ^ d ≠ 0 := pow_ne_zero d hR_pos.ne'
        have hA2n : Afunc d 2 ≠ 0 := hA2_pos.ne'
        field_simp
      rw [hcnt_eq]
      change |(if closed = true then cfg.cntClosed zs t else cfg.cntOpen zs t) -
          (N : ℝ) * Afunc d r / Afunc d 2| ≤
        CFinal d * ((N : ℝ) * Afunc d r / Afunc d 2) / Real.log (2 + r / hN_val)
      have hlog_den_pos : 0 < Real.log (2 + r / hN_val) :=
        Real.log_pos (by have : 0 < r / hN_val := div_pos (lt_of_lt_of_le hh_pos hr1) hh_pos; linarith)
      by_cases ht2 : 2 ≤ t
      · -- Main regime: 2 ≤ t ≤ 2 * R
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
        have hVt_pos : 0 < cfg.V t := Vvol_pos hd hR_pos (by linarith) ht_le_2R
        have hVt_ge : cA d * t ^ d ≤ cfg.V t := cA_mul_pow_le_Vvol hd hR_pos (by linarith) ht_le_2R
        have hcl_err : |cfg.cntClosed zs t - cfg.rhoR * cfg.V t| ≤
            2 * Clog d * cfg.V t / Real.log t := by
          have hm_err := (cfg.bfun_and_m_close_rhoR zs ht2 ht_le_2R).2
          have hrew : cfg.cntClosed zs t - cfg.rhoR * cfg.V t =
              (cfg.m zs t - cfg.rhoR) * cfg.V t := by
            unfold RescaledCfg.m
            rw [sub_mul, div_mul_cancel₀ _ hVt_pos.ne']
          rw [hrew, abs_mul, abs_of_pos hVt_pos]
          calc
            |cfg.m zs t - cfg.rhoR| * cfg.V t ≤ (2 * Clog d / Real.log t) * cfg.V t :=
              mul_le_mul_of_nonneg_right hm_err hVt_pos.le
            _ = 2 * Clog d * cfg.V t / Real.log t := by ring
        have hbdry_err : cfg.cntClosed zs t - cfg.cntOpen zs t ≤
            (Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := by
          have h1 := (cfg.cntClosed_sub_cntOpen_le zs (t := t) (by linarith)).2
          have ht1_le : (t + 1) ^ (d - 1) ≤ (2 * t) ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
          have hlog_le_t : Real.log t ≤ t := by
            have := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
            linarith
          have htd : t ^ (d - 1) * t = t ^ d := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          have hcA_pos : 0 < cA d := cA_pos hd
          calc
            cfg.cntClosed zs t - cfg.cntOpen zs t ≤ Csh d * (t + 1) ^ (d - 1) := h1
            _ ≤ Csh d * (2 * t) ^ (d - 1) :=
              mul_le_mul_of_nonneg_left ht1_le (Csh_pos hd).le
            _ = (Csh d * (2 : ℝ) ^ (d - 1) / cA d) * (cA d * t ^ d) / t := by
              rw [mul_pow]
              have hcAn : cA d ≠ 0 := hcA_pos.ne'
              have htn : t ≠ 0 := by linarith
              rw [← htd]
              field_simp
            _ ≤ (Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / t :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hVt_ge (by have := Csh_pos hd; positivity)) (by linarith)
            _ ≤ (Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t :=
              div_le_div_of_nonneg_left (by have := Csh_pos hd; positivity) hlogt_pos hlog_le_t
        have hboth_err : |(if closed then cfg.cntClosed zs t else cfg.cntOpen zs t) - cfg.rhoR * cfg.V t| ≤
            (2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := by
          cases closed
          · simp only [Bool.false_eq_true, ite_false]
            have htri : |cfg.cntOpen zs t - cfg.rhoR * cfg.V t| ≤
                |cfg.cntClosed zs t - cfg.rhoR * cfg.V t| + |cfg.cntClosed zs t - cfg.cntOpen zs t| := by
              have : cfg.cntOpen zs t - cfg.rhoR * cfg.V t =
                  (cfg.cntClosed zs t - cfg.rhoR * cfg.V t) - (cfg.cntClosed zs t - cfg.cntOpen zs t) := by
                ring
              rw [this]; exact abs_sub _ _
            have hnn := (cfg.cntClosed_sub_cntOpen_le zs (t := t) (by linarith)).1
            rw [abs_of_nonneg hnn] at htri
            calc
              |cfg.cntOpen zs t - cfg.rhoR * cfg.V t|
                  ≤ 2 * Clog d * cfg.V t / Real.log t +
                      (Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := by linarith
              _ = (2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := by ring
          · simp only [ite_true]
            have hnn : 0 ≤ (Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := by
              have := Csh_pos hd; have := cA_pos hd; positivity
            calc
              |cfg.cntClosed zs t - cfg.rhoR * cfg.V t| ≤ 2 * Clog d * cfg.V t / Real.log t := hcl_err
              _ ≤ 2 * Clog d * cfg.V t / Real.log t +
                    (Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := le_add_of_nonneg_right hnn
              _ = (2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := by ring
        -- Compare log(2 + r/h N) with log t
        have hCS_pos : 0 < CSep d := by
          unfold CSep; exact Real.rpow_pos_of_pos (mul_pos (C0_pos hd) hA2_pos) _
        have harg_le : 2 + r / hN_val ≤ (1 + CSep d) * t := by
          have hr_eq : r = t * δ := by
            dsimp only [t, δ]; rw [mul_comm cfg.R r, mul_assoc, mul_inv_cancel₀ hR_pos.ne', mul_one]
          have hdiv : r / hN_val ≤ CSep d * t := by
            rw [hr_eq, mul_div_assoc]
            calc
              t * (δ / hN_val) ≤ t * CSep d :=
                mul_le_mul_of_nonneg_left ((div_le_iff₀ hh_pos).mpr hδ_le) ht_pos.le
              _ = CSep d * t := mul_comm _ _
          linarith
        have hlog_cmp : Real.log (2 + r / hN_val) ≤
            (1 + Real.log (1 + CSep d) / Real.log 2) * Real.log t := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlogt_ge2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
          have hlog_CS : 0 ≤ Real.log (1 + CSep d) := Real.log_nonneg (by linarith)
          have h1 : Real.log (2 + r / hN_val) ≤ Real.log ((1 + CSep d) * t) :=
            Real.log_le_log (by have : 0 < r / hN_val := div_pos (lt_of_lt_of_le hh_pos hr1) hh_pos; linarith) harg_le
          rw [Real.log_mul (by linarith) ht_pos.ne'] at h1
          have h2 : Real.log (1 + CSep d) ≤ Real.log (1 + CSep d) / Real.log 2 * Real.log t := by
            have hratio : 1 ≤ Real.log t / Real.log 2 := (one_le_div hlog2).mpr hlogt_ge2
            calc
              Real.log (1 + CSep d) = Real.log (1 + CSep d) * 1 := (mul_one _).symm
              _ ≤ Real.log (1 + CSep d) * (Real.log t / Real.log 2) :=
                mul_le_mul_of_nonneg_left hratio hlog_CS
              _ = Real.log (1 + CSep d) / Real.log 2 * Real.log t := by ring
          linarith
        have hClarge_le : C_disc_large d ≤ CFinal d :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hexp_eq]
        have hVt_le_exp : cfg.V t ≤ cfg.rhoR * cfg.V t / cRho d := by
          rw [le_div_iff₀ cRho_pos]
          calc
            cfg.V t * cRho d = cRho d * cfg.V t := mul_comm _ _
            _ ≤ cfg.rhoR * cfg.V t := mul_le_mul_of_nonneg_right hrho_ge hVt_pos.le
        have hcoef_nn : 0 ≤ 2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d := by
          have := Clog_pos hd; have := Csh_pos hd; have := cA_pos hd; positivity
        have hfac_pos : 0 < 1 + Real.log (1 + CSep d) / Real.log 2 := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlog_CS : 0 ≤ Real.log (1 + CSep d) := Real.log_nonneg (by linarith)
          positivity
        calc
          |(if closed then cfg.cntClosed zs t else cfg.cntOpen zs t) - cfg.rhoR * cfg.V t|
              ≤ (2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) * cfg.V t / Real.log t := hboth_err
          _ ≤ (2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) * (cfg.rhoR * cfg.V t / cRho d) / Real.log t :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVt_le_exp hcoef_nn) hlogt_pos.le
          _ = ((2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) / cRho d) * (cfg.rhoR * cfg.V t) / Real.log t := by
              ring
          _ ≤ C_disc_large d * (cfg.rhoR * cfg.V t) / Real.log (2 + r / hN_val) := by
              rw [div_le_div_iff₀ hlogt_pos hlog_den_pos]
              unfold C_disc_large
              have hnn : 0 ≤ (2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) / cRho d * (cfg.rhoR * cfg.V t) :=
                mul_nonneg (div_nonneg hcoef_nn cRho_pos.le)
                  (mul_nonneg (cRho_pos.le.trans hrho_ge) hVt_pos.le)
              calc
                _ ≤ ((2 * Clog d + Csh d * (2 : ℝ) ^ (d - 1) / cA d) / cRho d * (cfg.rhoR * cfg.V t)) *
                      ((1 + Real.log (1 + CSep d) / Real.log 2) * Real.log t) :=
                    mul_le_mul_of_nonneg_left hlog_cmp hnn
                _ = _ := by ring
          _ ≤ CFinal d * (cfg.rhoR * cfg.V t) / Real.log (2 + r / hN_val) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hClarge_le (mul_nonneg (cRho_pos.le.trans hrho_ge) hVt_pos.le))
                hlog_den_pos.le
      · -- Short regime: t < 2 (and h N ≤ r)
        have ht_lt2 : t < 2 := not_le.mp ht2
        have hcnt_le : (if closed then cfg.cntClosed zs t else cfg.cntOpen zs t) ≤ C1 d * (3 : ℝ) ^ d := by
          have hsub_cl : cfg.cntClosed zs t ≤ cfg.cntClosed zs 2 := by
            unfold RescaledCfg.cntClosed
            exact_mod_cast Finset.card_le_card
              (s := Finset.univ.filter (fun i : Fin N => cfg.dR zs (cfg.x i) ≤ t))
              (t := Finset.univ.filter (fun i : Fin N => cfg.dR zs (cfg.x i) ≤ 2))
              (fun i hi => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans ht_lt2.le⟩)
          have hsub_op : cfg.cntOpen zs t ≤ cfg.cntClosed zs t := by
            linarith [(cfg.cntClosed_sub_cntOpen_le zs (t := t) ht_pos.le).1]
          have h2le : cfg.cntClosed zs 2 ≤ C1 d * (3 : ℝ) ^ d := by
            simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
              cfg.cntClosed_le zs (t := 2) (by norm_num)
          cases closed
          · simp only [Bool.false_eq_true, ite_false]; exact hsub_op.trans (hsub_cl.trans h2le)
          · simp only [ite_true]; exact hsub_cl.trans h2le
        have hcnt_nn : 0 ≤ (if closed then cfg.cntClosed zs t else cfg.cntOpen zs t) := by
          cases closed <;> simp [RescaledCfg.cntClosed, RescaledCfg.cntOpen]
        have hexp_le : (N : ℝ) * Afunc d r / Afunc d 2 ≤ C0 d * (2 : ℝ) ^ d / (d : ℝ) := by
          rw [hexp_eq]
          have hVt_le : cfg.V t ≤ (2 : ℝ) ^ d / (d : ℝ) := by
            have h1 := Vvol_le_pow_div hd hR_pos ht_pos.le ht_le_2R
            have h2 : t ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ ht_pos.le ht_lt2.le d
            exact h1.trans (div_le_div_of_nonneg_right h2 hd_pos.le)
          calc
            cfg.rhoR * cfg.V t ≤ C0 d * ((2 : ℝ) ^ d / (d : ℝ)) :=
              mul_le_mul hrho_le hVt_le (Vvol_pos hd hR_pos ht_pos ht_le_2R).le (C0_pos hd).le
            _ = C0 d * (2 : ℝ) ^ d / (d : ℝ) := by ring
        have hexp_nn : 0 ≤ (N : ℝ) * Afunc d r / Afunc d 2 := by
          rw [hexp_eq]; exact mul_nonneg (cRho_pos.le.trans hrho_ge) (Vvol_pos hd hR_pos ht_pos ht_le_2R).le
        have habs_le : |(if closed then cfg.cntClosed zs t else cfg.cntOpen zs t) -
            (N : ℝ) * Afunc d r / Afunc d 2| ≤
            C1 d * (3 : ℝ) ^ d + C0 d * (2 : ℝ) ^ d / (d : ℝ) := by
          rw [abs_le]
          constructor <;> linarith
        have hr_div_le : r / hN_val ≤ 2 * CSep d := by
          have hr_eq : r = t * δ := by
            dsimp only [t, δ]; rw [mul_comm cfg.R r, mul_assoc, mul_inv_cancel₀ hR_pos.ne', mul_one]
          rw [hr_eq, mul_div_assoc]
          exact mul_le_mul ht_lt2.le ((div_le_iff₀ hh_pos).mpr hδ_le)
            (div_nonneg hδ_pos.le hh_pos.le) (by norm_num)
        have hlog_le : Real.log (2 + r / hN_val) ≤ Real.log (2 + 2 * CSep d) :=
          Real.log_le_log (by have : 0 < r / hN_val := div_pos (lt_of_lt_of_le hh_pos hr1) hh_pos; linarith)
            (by linarith)
        have hCshort_le : C_disc_short d ≤ CFinal d :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have hexp_lb := hexp_ge r hr1 hr2
        have hcAA_pos : 0 < cA d / Afunc d 2 := div_pos (cA_pos hd) hA2_pos
        have hstep : C1 d * (3 : ℝ) ^ d + C0 d * (2 : ℝ) ^ d / (d : ℝ) ≤
            CFinal d * ((N : ℝ) * Afunc d r / Afunc d 2) / Real.log (2 + r / hN_val) := by
          rw [le_div_iff₀ hlog_den_pos]
          have hsum_nn : 0 ≤ C1 d * (3 : ℝ) ^ d + C0 d * (2 : ℝ) ^ d / (d : ℝ) := by
            have := C1_pos hd; have := C0_pos hd; positivity
          calc
            (C1 d * (3 : ℝ) ^ d + C0 d * (2 : ℝ) ^ d / (d : ℝ)) * Real.log (2 + r / hN_val)
                ≤ (C1 d * (3 : ℝ) ^ d + C0 d * (2 : ℝ) ^ d / (d : ℝ)) * Real.log (2 + 2 * CSep d) :=
                  mul_le_mul_of_nonneg_left hlog_le hsum_nn
            _ = C_disc_short d * (cA d / Afunc d 2) := by
                  unfold C_disc_short
                  exact (div_mul_cancel₀ _ hcAA_pos.ne').symm
            _ ≤ CFinal d * ((N : ℝ) * Afunc d r / Afunc d 2) :=
                  mul_le_mul hCshort_le hexp_lb hcAA_pos.le (CFinal_pos hd).le
        exact habs_le.trans hstep

end GeoLogCrit

end
