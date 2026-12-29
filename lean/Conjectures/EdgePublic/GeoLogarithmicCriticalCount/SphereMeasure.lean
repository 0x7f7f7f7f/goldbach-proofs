import Mathlib

noncomputable section

namespace GeoLogCrit

open scoped BigOperators ENNReal NNReal Pointwise
open Set Filter Topology MeasureTheory Metric

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
abbrev S (d : ℕ) := Metric.sphere (0 : E d) 1

def toE {d : ℕ} (x : Fin (d + 1) → ℝ) : E d := WithLp.toLp 2 x

lemma norm_toE_eq_sqrt {d : ℕ} (x : Fin (d + 1) → ℝ) :
    ‖toE x‖ = Real.sqrt (∑ i : Fin (d + 1), (x i) ^ 2) := by
  simp [toE, EuclideanSpace.norm_eq]

lemma norm_toE_eq_one_iff {d : ℕ} (x : Fin (d + 1) → ℝ) :
    ‖toE x‖ = 1 ↔ ∑ i : Fin (d + 1), (x i) ^ 2 = 1 := by
  rw [norm_toE_eq_sqrt]
  constructor
  · intro h
    have hsq := congrArg (fun t => t ^ 2) h
    simp only [one_pow] at hsq
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
  · intro h
    rw [h, Real.sqrt_one]

lemma dist_toE_eq_chord {d : ℕ} (x y : Fin (d + 1) → ℝ) :
    dist (toE x) (toE y) = Real.sqrt (∑ i : Fin (d + 1), (x i - y i) ^ 2) := by
  simp [toE, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

lemma sphere_dist_le_two {d : ℕ} (w z : S d) : dist w.1 z.1 ≤ 2 := by
  calc
    dist w.1 z.1 ≤ dist w.1 0 + dist 0 z.1 := dist_triangle w.1 0 z.1
    _ = ‖w.1‖ + ‖z.1‖ := by simp [dist_eq_norm]
    _ = 1 + 1 := by rw [mem_sphere_zero_iff_norm.mp w.2, mem_sphere_zero_iff_norm.mp z.2]
    _ = 2 := by norm_num

/-! ### Part 1: Radial Density `Adens`, Cap Volume `Afunc`, and Sphere Measure `σ` -/

def Adens (d : ℕ) (t : ℝ) : ℝ :=
  t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)

def Afunc (d : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, Adens d t

lemma continuous_Adens {d : ℕ} (hd : 2 ≤ d) : Continuous (Adens d) := by
  unfold Adens
  have hp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  exact (continuous_pow (d - 1)).mul
    ((Real.continuous_rpow_const hp).comp (by fun_prop))

lemma intervalIntegrable_Adens {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    IntervalIntegrable (Adens d) volume a b :=
  (continuous_Adens hd).intervalIntegrable a b

lemma Adens_nonneg {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    0 ≤ Adens d t := by
  unfold Adens
  have h1 : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith
  exact mul_nonneg (pow_nonneg ht0 _) (Real.rpow_nonneg h1 _)

lemma Adens_le_pow {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Adens d t ≤ t ^ (d - 1) := by
  unfold Adens
  have hp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  have h1 : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith
  have h2 : 1 - t ^ 2 / 4 ≤ 1 := by nlinarith
  have h3 : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
    Real.rpow_le_one h1 h2 hp
  calc
    t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)
        ≤ t ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left h3 (pow_nonneg ht0 _)
    _ = t ^ (d - 1) := mul_one _

lemma one_sub_rpow_le {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hp : 0 ≤ p) :
    0 ≤ 1 - (1 - x) ^ p ∧ 1 - (1 - x) ^ p ≤ (p + 1) * x := by
  have h1x : 0 ≤ 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  refine ⟨by linarith [Real.rpow_le_one h1x h1x1 hp], ?_⟩
  rcases le_or_gt p 1 with hp1 | hp1
  · have hge : 1 - x ≤ (1 - x) ^ p := by
      rcases eq_or_lt_of_le h1x with h0 | hpos
      · rw [← h0]
        rcases eq_or_lt_of_le hp with rfl | hpp
        · simp
        · rw [Real.zero_rpow hpp.ne']
      · calc
          1 - x = (1 - x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 - x) ^ p := Real.rpow_le_rpow_of_exponent_ge hpos h1x1 hp1
    nlinarith
  · rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · simp
    rcases eq_or_lt_of_le hx1 with rfl | hxlt1
    · rw [sub_self, Real.zero_rpow (by linarith)]
      linarith
    have hderiv : ∀ t ∈ Ico (0 : ℝ) x,
        HasDerivAt (fun u => (1 - u) ^ p) (-p * (1 - t) ^ (p - 1)) t := by
      intro t ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := h1.rpow_const (p := p) (Or.inl hpos.ne')
      convert h2 using 1
      ring
    have hcont : ContinuousOn (fun u => (1 - u) ^ p) (Icc 0 x) :=
      ((Real.continuous_rpow_const hp).comp (by fun_prop)).continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => (1 - u) ^ p)
      (fun t => -p * (1 - t) ^ (p - 1)) hxpos hcont
      (fun t ht => hderiv t ⟨ht.1.le, ht.2⟩)
    simp only [sub_zero, Real.one_rpow] at hslope
    have hc0 : 0 ≤ 1 - c := by linarith [hc.2]
    have hc1 : 1 - c ≤ 1 := by linarith [hc.1]
    have hcp : (1 - c) ^ (p - 1) ≤ 1 := Real.rpow_le_one hc0 hc1 (by linarith)
    have hdiff : (1 - x) ^ p - 1 = (-p * (1 - c) ^ (p - 1)) * x := by
      rw [eq_div_iff hxpos.ne'] at hslope
      linarith
    have hmul : p * (1 - c) ^ (p - 1) * x ≤ p * x := by
      have : p * (1 - c) ^ (p - 1) ≤ p := by nlinarith
      nlinarith
    linarith

lemma one_sub_Adens_factor_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    0 ≤ 1 - (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ∧
      1 - (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ (d : ℝ) / 8 * t ^ 2 := by
  have hx0 : 0 ≤ t ^ 2 / 4 := by positivity
  have hx1 : t ^ 2 / 4 ≤ 1 := by nlinarith
  have hp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  obtain ⟨h1, h2⟩ := one_sub_rpow_le hx0 hx1 hp
  refine ⟨h1, ?_⟩
  have hcoef : (((d : ℝ) - 2) / 2 + 1) * (t ^ 2 / 4) = (d : ℝ) / 8 * t ^ 2 := by ring
  linarith

def cA (d : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) / ((d : ℝ) * (2 : ℝ) ^ d)

lemma cA_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cA d := by
  unfold cA
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  positivity

lemma integral_pow_pred {d : ℕ} (hd : 2 ≤ d) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, t ^ (d - 1) = r ^ d / (d : ℝ) := by
  rw [integral_pow, Nat.sub_add_cancel (by omega), zero_pow (by omega), sub_zero]
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ d by omega)
  rw [hcast]

lemma Afunc_le_pow_div {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    Afunc d r ≤ r ^ d / (d : ℝ) := by
  unfold Afunc
  rw [← integral_pow_pred hd r]
  refine intervalIntegral.integral_mono_on hr0 (intervalIntegrable_Adens hd 0 r)
    ((continuous_pow (d - 1)).intervalIntegrable 0 r) ?_
  intro t ht
  exact Adens_le_pow hd ht.1 (ht.2.trans hr2)

lemma pow_div_sub_Afunc_le {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    0 ≤ r ^ d / (d : ℝ) - Afunc d r ∧
      r ^ d / (d : ℝ) - Afunc d r ≤ (d : ℝ) / (8 * ((d : ℝ) + 2)) * r ^ (d + 2) := by
  refine ⟨sub_nonneg.mpr (Afunc_le_pow_div hd hr0 hr2), ?_⟩
  unfold Afunc
  have hpow2 : ∫ t in (0 : ℝ)..r, (d : ℝ) / 8 * t ^ (d + 1) =
      (d : ℝ) / (8 * ((d : ℝ) + 2)) * r ^ (d + 2) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    have hcast : ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [← integral_pow_pred hd r,
    ← intervalIntegral.integral_sub ((continuous_pow (d - 1)).intervalIntegrable 0 r)
      (intervalIntegrable_Adens hd 0 r), ← hpow2]
  refine intervalIntegral.integral_mono_on hr0
    (((continuous_pow (d - 1)).intervalIntegrable 0 r).sub (intervalIntegrable_Adens hd 0 r))
    (((continuous_const.mul (continuous_pow (d + 1))).intervalIntegrable 0 r)) ?_
  intro t ht
  have hfac := (one_sub_Adens_factor_le hd ht.1 (ht.2.trans hr2)).2
  have hrew : t ^ (d - 1) - Adens d t =
      t ^ (d - 1) * (1 - (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) := by
    unfold Adens; ring
  rw [hrew]
  calc
    t ^ (d - 1) * (1 - (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
        ≤ t ^ (d - 1) * ((d : ℝ) / 8 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg ht.1 _)
    _ = (d : ℝ) / 8 * t ^ (d + 1) := by
          have hexp : d - 1 + 2 = d + 1 := by omega
          calc
            t ^ (d - 1) * ((d : ℝ) / 8 * t ^ 2) = (d : ℝ) / 8 * (t ^ (d - 1) * t ^ 2) := by ring
            _ = (d : ℝ) / 8 * t ^ (d - 1 + 2) := by rw [← pow_add]
            _ = (d : ℝ) / 8 * t ^ (d + 1) := by rw [hexp]

lemma Afunc_mono {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2) :
    Afunc d a ≤ Afunc d b := by
  unfold Afunc
  have hsub := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Adens hd 0 a) (intervalIntegrable_Adens hd a b)
  rw [← hsub]
  have hnn : 0 ≤ ∫ t in a..b, Adens d t :=
    intervalIntegral.integral_nonneg hab fun t ht =>
      Adens_nonneg (ha0.trans ht.1) (ht.2.trans hb2)
  linarith

lemma cA_mul_pow_le_Afunc {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    cA d * r ^ d ≤ Afunc d r := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hle1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * s ^ d / (d : ℝ) ≤ Afunc d s := by
    intro s hs0 hs1
    unfold Afunc
    have hpow : ∫ t in (0 : ℝ)..s, (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * t ^ (d - 1) =
        (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * s ^ d / (d : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow_pred hd s, mul_div_assoc]
    rw [← hpow]
    refine intervalIntegral.integral_mono_on hs0
      ((continuous_const.mul (continuous_pow (d - 1))).intervalIntegrable 0 s)
      (intervalIntegrable_Adens hd 0 s) ?_
    intro t ht
    unfold Adens
    have hp : 0 ≤ ((d : ℝ) - 2) / 2 := by
      have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
      linarith
    have h34 : (3 / 4 : ℝ) ≤ 1 - t ^ 2 / 4 := by
      have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, hs1]
      linarith
    have hrpow : (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) ≤ (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) :=
      Real.rpow_le_rpow (by norm_num) h34 hp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hrpow (pow_nonneg ht.1 _)
  rcases le_or_gt r 1 with hr1 | hr1
  · calc
      cA d * r ^ d = (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * r ^ d / (d : ℝ) / (2 : ℝ) ^ d := by
        unfold cA; ring
      _ ≤ (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * r ^ d / (d : ℝ) := by
        apply div_le_self (by positivity)
        have : (1 : ℝ) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
        simpa using this
      _ ≤ Afunc d r := hle1 r hr0 hr1
  · calc
      cA d * r ^ d ≤ cA d * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr2 d) (cA_pos hd).le
      _ = (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * (1 : ℝ) ^ d / (d : ℝ) := by
        unfold cA
        simp only [one_pow, mul_one]
        have h2p : ((2 : ℝ) ^ d) ≠ 0 := by positivity
        field_simp
      _ ≤ Afunc d 1 := hle1 1 (by norm_num) le_rfl
      _ ≤ Afunc d r := Afunc_mono hd (by norm_num) hr1.le hr2

lemma Afunc_pos {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    0 < Afunc d r :=
  lt_of_lt_of_le (mul_pos (cA_pos hd) (pow_pos hr0 d)) (cA_mul_pow_le_Afunc hd hr0.le hr2)

/-! ### Normalized Sphere Measure `σ` and Isometry Invariance -/

def muSphere (d : ℕ) : Measure (S d) :=
  (volume : Measure (E d)).toSphere

def sigma (d : ℕ) : Measure (S d) :=
  (muSphere d Set.univ)⁻¹ • muSphere d

lemma muSphere_univ_pos (d : ℕ) : 0 < muSphere d Set.univ := by
  unfold muSphere
  have : Nontrivial (E d) := by
    refine ⟨⟨EuclideanSpace.single 0 1, 0, ?_⟩⟩
    intro h
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp at this
  exact Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero (μ := (volume : Measure (E d))))

lemma muSphere_univ_ne_top (d : ℕ) : muSphere d Set.univ ≠ ⊤ := by
  unfold muSphere
  exact measure_ne_top _ _

instance instIsProbabilityMeasure_sigma (d : ℕ) : IsProbabilityMeasure (sigma d) := by
  refine ⟨?_⟩
  unfold sigma
  rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (muSphere_univ_pos d).ne' (muSphere_univ_ne_top d)]

def sphereIsoEquiv {d : ℕ} (T : E d ≃ₗᵢ[ℝ] E d) : S d ≃ᵐ S d where
  toFun w := ⟨T w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩
  invFun w := ⟨T.symm w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩
  left_inv w := Subtype.ext (T.symm_apply_apply w.1)
  right_inv w := Subtype.ext (T.apply_symm_apply w.1)
  measurable_toFun := (T.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (T.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

lemma measurePreserving_sphereIsoEquiv_muSphere {d : ℕ} (T : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (sphereIsoEquiv T) (muSphere d) (muSphere d) := by
  refine ⟨(sphereIsoEquiv T).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereIsoEquiv T).measurable hs]
  unfold muSphere
  rw [Measure.toSphere_apply' volume ((sphereIsoEquiv T).measurable hs),
    Measure.toSphere_apply' volume hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((↑) '' (sphereIsoEquiv T ⁻¹' s)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨r, hr, T w.1, ⟨sphereIsoEquiv T w, hw, rfl⟩, ?_⟩
      exact (T.map_smul r w.1).symm
    · rintro ⟨r, hr, y, ⟨w, hw, rfl⟩, hTx⟩
      refine ⟨r, hr, T.symm w.1, ⟨(sphereIsoEquiv T).symm w, ?_, rfl⟩, ?_⟩
      · simpa [mem_preimage] using hw
      · apply T.injective
        rw [T.map_smul, T.apply_symm_apply]
        exact hTx
  have hU_eq : Ioo (0 : ℝ) 1 • ((↑) '' s) =
      (Subtype.val ∘ (homeomorphUnitSphereProd (E d)).symm) ''
        (s ×ˢ Iio ⟨(1 : ℝ), mem_Ioi.2 one_pos⟩) := by
    rw [image_comp, Homeomorph.image_symm]
    ext x
    simp only [Set.mem_smul, mem_image, mem_preimage, mem_prod, mem_Iio]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨w, hw, rfl⟩, rfl⟩
      have hne : r • w.1 ≠ 0 := by
        intro h0
        have := congrArg norm h0
        simp [norm_smul, abs_of_pos hr0, mem_sphere_zero_iff_norm.mp w.2, hr0.ne'] at this
      refine ⟨⟨r • w.1, hne⟩, ?_, rfl⟩
      constructor
      · convert hw using 1
        apply Subtype.ext
        simp [homeomorphUnitSphereProd_apply_fst_coe, norm_smul, abs_of_pos hr0,
          mem_sphere_zero_iff_norm.mp w.2, inv_smul_smul₀ hr0.ne']
      · rw [Subtype.mk_lt_mk]
        simpa [homeomorphUnitSphereProd_apply_snd_coe, norm_smul, abs_of_pos hr0,
          mem_sphere_zero_iff_norm.mp w.2] using hr1
    · rintro ⟨⟨y, hne⟩, ⟨hw, hr1⟩, rfl⟩
      have hnpos : 0 < ‖y‖ := norm_pos_iff.mpr hne
      have hr1' : ‖y‖ < 1 := by
        have := Subtype.coe_lt_coe.mpr hr1
        simpa [homeomorphUnitSphereProd_apply_snd_coe] using this
      refine ⟨‖y‖, ⟨hnpos, hr1'⟩, (homeomorphUnitSphereProd (E d) ⟨y, hne⟩).1.1,
        ⟨(homeomorphUnitSphereProd (E d) ⟨y, hne⟩).1, hw, rfl⟩, ?_⟩
      simp [homeomorphUnitSphereProd_apply_fst_coe, smul_inv_smul₀ hnpos.ne']
  have hU : MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [hU_eq]
    have hemb : MeasurableEmbedding ((Subtype.val : ({(0 : E d)}ᶜ : Set (E d)) → E d) ∘
        (homeomorphUnitSphereProd (E d)).symm) :=
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E d)).compl).comp
        (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (E d)).symm)
    exact hemb.measurableSet_image.mpr (hs.prod measurableSet_Iio)
  rw [hpre]
  exact T.measurePreserving.measure_preimage hU.nullMeasurableSet

lemma measurePreserving_sphereIsoEquiv_sigma {d : ℕ} (T : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (sphereIsoEquiv T) (sigma d) (sigma d) := by
  have h := measurePreserving_sphereIsoEquiv_muSphere T
  refine ⟨h.measurable, ?_⟩
  unfold sigma
  rw [Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

/-! ### Householder Reflection on `E d` -/

def e0 (d : ℕ) : S d :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

def householderFun {d : ℕ} (v : E d) (x : E d) : E d :=
  x - ((2 * inner ℝ x v) / ‖v‖ ^ 2) • v

lemma householder_involutive {d : ℕ} {v : E d} (hv : v ≠ 0) (x : E d) :
    householderFun v (householderFun v x) = x := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
  unfold householderFun
  have hinner : inner ℝ (x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v) v = -inner ℝ x v := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    ring
  rw [hinner]
  have hcoef : 2 * -inner ℝ x v / ‖v‖ ^ 2 = -(2 * inner ℝ x v / ‖v‖ ^ 2) := by ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma householder_norm {d : ℕ} {v : E d} (hv : v ≠ 0) (x : E d) :
    ‖householderFun v x‖ = ‖x‖ := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
  have hsq : ‖householderFun v x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold householderFun
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  nlinarith [norm_nonneg (householderFun v x), norm_nonneg x]

def householderIso {d : ℕ} (z : S d) : E d ≃ₗᵢ[ℝ] E d :=
  if h : z.1 = (e0 d).1 then
    LinearIsometryEquiv.refl ℝ (E d)
  else
    let v := z.1 - (e0 d).1
    have hv : v ≠ 0 := sub_ne_zero.mpr h
    { toFun := householderFun v
      invFun := householderFun v
      left_inv := householder_involutive hv
      right_inv := householder_involutive hv
      map_add' := fun x y => by
        unfold householderFun
        rw [inner_add_left, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        unfold householderFun
        rw [inner_smul_left, RingHom.id_apply]
        simp only [conj_trivial]
        have hsm : (2 * (c * inner ℝ x v) / ‖v‖ ^ 2) • v =
            c • ((2 * inner ℝ x v / ‖v‖ ^ 2) • v) := by
          rw [smul_smul]
          congr 1
          ring
        rw [hsm, ← smul_sub]
      norm_map' := householder_norm hv }

lemma householderIso_apply_e0 {d : ℕ} (z : S d) :
    householderIso z (e0 d).1 = z.1 := by
  unfold householderIso
  split_ifs with h
  · exact h.symm
  · dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, householderFun]
    set v := z.1 - (e0 d).1
    have hv : v ≠ 0 := sub_ne_zero.mpr h
    have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have he1 : ‖(e0 d).1‖ = 1 := mem_sphere_zero_iff_norm.mp (e0 d).2
    have hsq : ‖v‖ ^ 2 = 2 - 2 * inner ℝ (e0 d).1 z.1 := by
      have : ‖v‖ ^ 2 = ‖z.1‖ ^ 2 - 2 * inner ℝ z.1 (e0 d).1 + ‖(e0 d).1‖ ^ 2 :=
        norm_sub_sq_real z.1 (e0 d).1
      rw [hz1, he1, real_inner_comm] at this
      linarith
    have hnum : 2 * inner ℝ (e0 d).1 v = -‖v‖ ^ 2 := by
      have : inner ℝ (e0 d).1 v = inner ℝ (e0 d).1 z.1 - inner ℝ (e0 d).1 (e0 d).1 :=
        inner_sub_right _ _ _
      rw [real_inner_self_eq_norm_sq, he1] at this
      linarith
    rw [hnum, neg_div, div_self hvn, neg_one_smul, sub_neg_eq_add]
    simp [v]

/-! ### Exact Radial Lintegral Formula on `S d` -/

abbrev E' (d : ℕ) := EuclideanSpace ℝ (Fin d)

def splitIso (d : ℕ) : E d ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E' d) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (fun i : Fin d => (WithLp.ofLp p).2 i))
  left_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp
    · ext i; simp
  map_add' x y := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp
    · ext i; simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp
    · ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))),
      norm_nonneg x]

def splitMeasEquiv (d : ℕ) : E d ≃ᵐ ℝ × E' d :=
  (splitIso d).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℝ × E' d)).symm

lemma measurePreserving_splitMeasEquiv (d : ℕ) :
    MeasurePreserving (splitMeasEquiv d) volume volume :=
  (splitIso d).measurePreserving.trans
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (E' d))

lemma norm_splitMeasEquiv_symm {d : ℕ} (a : ℝ) (y : E' d) :
    ‖(splitMeasEquiv d).symm (a, y)‖ = Real.sqrt (a ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖(splitMeasEquiv d).symm (a, y)‖ = ‖WithLp.toLp 2 (a, y)‖ := by
    change ‖(splitIso d).symm (WithLp.toLp 2 (a, y))‖ = ‖WithLp.toLp 2 (a, y)‖
    exact (splitIso d).symm.norm_map (WithLp.toLp 2 (a, y))
  rw [h1]
  have hsq : ‖WithLp.toLp 2 (a, y)‖ ^ 2 = a ^ 2 + ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma apply_zero_splitMeasEquiv_symm {d : ℕ} (a : ℝ) (y : E' d) :
    ((splitMeasEquiv d).symm (a, y)) 0 = a := by
  rfl

/-- Rescaling a `lintegral` on a finite-dimensional real inner product space by a positive scalar. -/
lemma lintegral_comp_smul_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {μ : Measure F} [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (f : F → ℝ≥0∞) :
    ∫⁻ x, f (r • x) ∂μ = ENNReal.ofReal ((r ^ Module.finrank ℝ F)⁻¹) * ∫⁻ x, f x ∂μ := by
  let e : F ≃ᵐ F := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have hmap : Measure.map e μ = ENNReal.ofReal ((r ^ Module.finrank ℝ F)⁻¹) • μ := by
    have := Measure.map_addHaar_smul μ hr.ne'
    simpa [e, abs_of_pos (inv_pos.mpr (pow_pos hr _))] using this
  have h := lintegral_map_equiv f e (μ := μ)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

lemma lintegral_comp_mul_pos {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f (r * x) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have h := lintegral_comp_smul_pos (F := ℝ) (μ := volume) hr f
  simpa [smul_eq_mul] using h

/-- The diffeomorphism `φ(t) = (1 - t^2/2) / (t * √(1 - t^2/4))` from `(0, 2)` onto `ℝ`. -/
def phiMap (t : ℝ) : ℝ :=
  (1 - t ^ 2 / 2) / (t * Real.sqrt (1 - t ^ 2 / 4))

lemma one_add_phiMap_sq {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    1 + phiMap t ^ 2 = (t ^ 2 * (1 - t ^ 2 / 4))⁻¹ := by
  unfold phiMap
  have h1 : 0 < 1 - t ^ 2 / 4 := by nlinarith
  have hsq : (t * Real.sqrt (1 - t ^ 2 / 4)) ^ 2 = t ^ 2 * (1 - t ^ 2 / 4) := by
    rw [mul_pow, Real.sq_sqrt h1.le]
  rw [div_pow, hsq]
  have hden : t ^ 2 * (1 - t ^ 2 / 4) ≠ 0 := by positivity
  have h4 : 4 - t ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

lemma phiMap_div_sqrt {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    phiMap t / Real.sqrt (1 + phiMap t ^ 2) = 1 - t ^ 2 / 2 := by
  rw [one_add_phiMap_sq ht0 ht2]
  have h1 : 0 < 1 - t ^ 2 / 4 := by nlinarith
  have hsqrt : Real.sqrt ((t ^ 2 * (1 - t ^ 2 / 4))⁻¹) = (t * Real.sqrt (1 - t ^ 2 / 4))⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
  rw [hsqrt, div_inv_eq_mul]
  unfold phiMap
  have hden : t * Real.sqrt (1 - t ^ 2 / 4) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hden

lemma hasDerivAt_phiMap {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    HasDerivAt phiMap (-(t ^ 2 * (1 - t ^ 2 / 4) ^ ((3 : ℝ) / 2))⁻¹) t := by
  have h1 : 0 < 1 - t ^ 2 / 4 := by nlinarith
  have hnum : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
    have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (0 - 2 * t / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hp.div_const 2)
    convert h2 using 1
    ring
  have hrad : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 4) (-t / 2) t := by
    have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 4) (0 - 2 * t / 4) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hp.div_const 4)
    convert h2 using 1
    ring
  have hsq : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2 / 4))
      (-t / (4 * Real.sqrt (1 - t ^ 2 / 4))) t := by
    have h2 := hrad.sqrt h1.ne'
    convert h2 using 1
    ring
  have hden : HasDerivAt (fun u : ℝ => u * Real.sqrt (1 - u ^ 2 / 4))
      (Real.sqrt (1 - t ^ 2 / 4) + t * (-t / (4 * Real.sqrt (1 - t ^ 2 / 4)))) t := by
    have hm := (hasDerivAt_id t).mul hsq
    change HasDerivAt (fun u : ℝ => u * Real.sqrt (1 - u ^ 2 / 4))
      (1 * Real.sqrt (1 - t ^ 2 / 4) + t * (-t / (4 * Real.sqrt (1 - t ^ 2 / 4)))) t at hm
    simpa only [one_mul] using hm
  have hden_ne : t * Real.sqrt (1 - t ^ 2 / 4) ≠ 0 := by positivity
  have hq : HasDerivAt phiMap
      ((-t * (t * Real.sqrt (1 - t ^ 2 / 4)) -
        (1 - t ^ 2 / 2) * (Real.sqrt (1 - t ^ 2 / 4) + t * (-t / (4 * Real.sqrt (1 - t ^ 2 / 4))))) /
        (t * Real.sqrt (1 - t ^ 2 / 4)) ^ 2) t := hnum.div hden hden_ne
  convert hq using 1
  have hpow32 : (1 - t ^ 2 / 4) ^ ((3 : ℝ) / 2) = (1 - t ^ 2 / 4) * Real.sqrt (1 - t ^ 2 / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1.le (by norm_num)]
    norm_num
  rw [hpow32]
  set s := Real.sqrt (1 - t ^ 2 / 4)
  have hsne : s ≠ 0 := by positivity
  have hs2 : s ^ 2 = 1 - t ^ 2 / 4 := Real.sq_sqrt h1.le
  have hs_eq : (1 - t ^ 2 / 4) = s ^ 2 := hs2.symm
  rw [hs_eq]
  have h4s : t ^ 2 = 4 - 4 * s ^ 2 := by linarith [hs2]
  field_simp
  nlinarith [h4s]

lemma phiMap_strictAntiOn : StrictAntiOn phiMap (Ioo (0 : ℝ) 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 2) ?_ ?_
  · intro t ht
    exact (hasDerivAt_phiMap ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    have ht0 : 0 < t := ht.1
    rw [(hasDerivAt_phiMap ht.1 ht.2).deriv]
    have h1 : 0 < 1 - t ^ 2 / 4 := by nlinarith [ht.1, ht.2]
    have hpos : 0 < (t ^ 2 * (1 - t ^ 2 / 4) ^ ((3 : ℝ) / 2))⁻¹ := by positivity
    linarith

lemma phiMap_image_Ioo : phiMap '' Ioo (0 : ℝ) 2 = Set.univ := by
  refine eq_univ_iff_forall.mpr fun s => ?_
  set u := s / Real.sqrt (1 + s ^ 2)
  have hden : 0 < Real.sqrt (1 + s ^ 2) := by positivity
  have hu_lt : |u| < 1 := by
    rw [abs_div, abs_of_pos hden, div_lt_one hden]
    have : s ^ 2 < 1 + s ^ 2 := by linarith
    calc
      |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ < Real.sqrt (1 + s ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg s) this
  have hu_neg : -1 < u := (abs_lt.mp hu_lt).1
  have hu_pos : u < 1 := (abs_lt.mp hu_lt).2
  set t := Real.sqrt (2 - 2 * u)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = 2 - 2 * u := Real.sq_sqrt (by linarith)
  have ht_lt2 : t < 2 := by
    have : t ^ 2 < 4 := by linarith
    nlinarith
  refine ⟨t, ⟨ht_pos, ht_lt2⟩, ?_⟩
  have h1u : 1 - t ^ 2 / 2 = u := by linarith
  have h14 : 1 - t ^ 2 / 4 = (1 + u) / 2 := by linarith
  have hden_eq : t * Real.sqrt (1 - t ^ 2 / 4) = Real.sqrt (1 - u ^ 2) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 2 - 2 * u)]
    congr 1
    rw [h14]
    ring
  have h1u2 : 1 - u ^ 2 = (1 + s ^ 2)⁻¹ := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)]
    have : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  unfold phiMap
  rw [h1u, hden_eq, h1u2, Real.sqrt_inv, div_inv_eq_mul]
  dsimp only [u]
  exact div_mul_cancel₀ s hden.ne'

lemma lintegral_phiMap_change {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s : ℝ, g (s / Real.sqrt (1 + s ^ 2)) *
        ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d : ℝ) + 1) / 2))) =
      ∫⁻ t in Ioo (0 : ℝ) 2, g (1 - t ^ 2 / 2) * ENNReal.ofReal (Adens d t) := by
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 2)
    measurableSet_Ioo
    (fun t ht => (hasDerivAt_phiMap ht.1 ht.2).hasDerivWithinAt)
    phiMap_strictAntiOn.injOn
    (fun s => g (s / Real.sqrt (1 + s ^ 2)) *
      ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d : ℝ) + 1) / 2))))
  rw [phiMap_image_Ioo, Measure.restrict_univ] at hch
  rw [hch]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [phiMap_div_sqrt ht.1 ht.2, one_add_phiMap_sq ht.1 ht.2]
  have ht0 : 0 < t := ht.1
  have h1 : 0 < 1 - t ^ 2 / 4 := by nlinarith [ht.1, ht.2]
  have habs : |-(t ^ 2 * (1 - t ^ 2 / 4) ^ ((3 : ℝ) / 2))⁻¹| =
      (t ^ 2 * (1 - t ^ 2 / 4) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [habs, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
    Real.mul_rpow (sq_nonneg t) h1.le, ← Real.rpow_natCast t 2,
    ← Real.rpow_mul ht0.le]
  have h2mul : ((2 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2) = (d : ℝ) + 1 := by push_cast; ring
  rw [h2mul]
  have htp : t ^ ((d : ℝ) + 1) * (t ^ ((2 : ℕ) : ℝ))⁻¹ = t ^ (d - 1) := by
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← Real.rpow_natCast t (d - 1), hd1, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
    congr 1; push_cast; ring
  have h1p : (1 - t ^ ((2 : ℕ) : ℝ) / 4) ^ (((d : ℝ) + 1) / 2) *
      ((1 - t ^ ((2 : ℕ) : ℝ) / 4) ^ ((3 : ℝ) / 2))⁻¹ =
      (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by
    rw [Real.rpow_natCast t 2, ← Real.rpow_neg h1.le, ← Real.rpow_add h1]
    congr 1; ring
  unfold Adens
  rw [mul_inv, mul_mul_mul_comm, mul_comm (t ^ ((2 : ℕ) : ℝ))⁻¹, htp,
    mul_comm ((1 - t ^ ((2 : ℕ) : ℝ) / 4) ^ ((3 : ℝ) / 2))⁻¹, h1p]

lemma lintegral_exp_neg_sq_mul_pow_pos_lt_top (d : ℕ) :
    0 < (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-(r ^ 2)))) ∧
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-(r ^ 2)))) < ⊤ := by
  constructor
  · rw [lintegral_pos_iff_support]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support
          (fun r : ℝ => ENNReal.ofReal (r ^ d * Real.exp (-(r ^ 2)))) := by
        intro r hr
        simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact mul_pos (pow_pos hr d) (Real.exp_pos _)
      have hmeas : (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) = ⊤ := by
        rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
      exact pos_iff_ne_zero.mpr (fun h0 => by
        have hle := measure_mono (μ := volume.restrict (Ioi (0 : ℝ))) hsub
        rw [hmeas, h0] at hle
        exact ENNReal.top_ne_zero (le_antisymm hle bot_le))
    · fun_prop
  · have hint : IntegrableOn (fun r : ℝ => r ^ d * Real.exp (-(r ^ 2))) (Ioi 0) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (d : ℝ))
        (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
      refine (h.integrableOn).congr_fun (fun r hr => ?_) measurableSet_Ioi
      simp [Real.rpow_natCast]
    have hlt := hint.2
    refine lt_of_le_of_lt ?_ hlt
    refine lintegral_mono fun r => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

lemma lintegral_coord0_sigma {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w : S d, g (w.1 0) ∂(sigma d) =
      (ENNReal.ofReal (Afunc d 2))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 2, g (1 - t ^ 2 / 2) * ENNReal.ofReal (Adens d t) := by
  -- Define the Gaussian test integral I(h) on E d.
  let gaussInt : (ℝ → ℝ≥0∞) → ℝ≥0∞ := fun h =>
    ∫⁻ x : E d, h (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2)))
  let Id : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-(r ^ 2)))
  let JE' : ℝ≥0∞ := ∫⁻ y : E' d, ENNReal.ofReal (‖y‖ * Real.exp (-(‖y‖ ^ 2)))
  -- Step 1: Polar coordinates on E d give gaussInt h = (∫⁻ w, h (w 0) ∂muSphere d) * Id.
  have hLHS : ∀ h : ℝ → ℝ≥0∞, Measurable h →
      gaussInt h = (∫⁻ w : S d, h (w.1 0) ∂(muSphere d)) * Id := by
    intro h hh
    have hzero : volume ({(0 : E d)} : Set (E d)) = 0 := measure_singleton 0
    have hcomp : gaussInt h =
        ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)),
          h (x.1 0 / ‖x.1‖) * ENNReal.ofReal (Real.exp (-(‖x.1‖ ^ 2)))
          ∂(volume.comap Subtype.val) := by
      calc
        gaussInt h = ∫⁻ x in ({(0 : E d)}ᶜ : Set (E d)),
            h (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2))) := by
          dsimp only [gaussInt]
          rw [restrict_compl_singleton]
        _ = ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)),
            h (x.1 0 / ‖x.1‖) * ENNReal.ofReal (Real.exp (-(‖x.1‖ ^ 2)))
            ∂(volume.comap Subtype.val) :=
          (lintegral_subtype_comap (μ := (volume : Measure (E d)))
            (measurableSet_singleton _).compl
            (fun x : E d => h (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2))))).symm
    rw [hcomp]
    have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
    have hfin : Module.finrank ℝ (E d) - 1 = d := by
      simp [E]
    rw [hfin] at hmp
    have hpol := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : S d × Ioi (0 : ℝ) => h (p.1.1 0) * ENNReal.ofReal (Real.exp (-(p.2.1 ^ 2))))
    have heq : ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)),
        h (x.1 0 / ‖x.1‖) * ENNReal.ofReal (Real.exp (-(‖x.1‖ ^ 2)))
          ∂(volume.comap Subtype.val) =
        ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)),
        h ((homeomorphUnitSphereProd (E d) x).1.1 0) *
          ENNReal.ofReal (Real.exp (-((homeomorphUnitSphereProd (E d) x).2.1 ^ 2)))
          ∂(volume.comap Subtype.val) := by
      refine lintegral_congr fun x => ?_
      simp only [homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [heq, hpol]
    have hm1 : Measurable (fun w : S d => h (w.1 0)) :=
      hh.comp ((EuclideanSpace.proj (0 : Fin (d + 1))).continuous.measurable.comp
        continuous_subtype_val.measurable)
    have hm2 : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r.1 ^ 2)))) := by
      fun_prop
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    congr 1
    dsimp only [Id, Measure.volumeIoiPow]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm2]
    simp only [Pi.mul_apply]
    have hsubIoi := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
      measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ d) * ENNReal.ofReal (Real.exp (-(r ^ 2))))
    rw [hsubIoi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) d)]
  -- Step 2: Product split E d ≃ᵐ ℝ × E' d + rescaling give gaussInt h = JE' * ∫⁻ ...
  have hRHS : ∀ h : ℝ → ℝ≥0∞, Measurable h →
      gaussInt h = JE' * ∫⁻ s : ℝ, h (s / Real.sqrt (1 + s ^ 2)) *
        ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d : ℝ) + 1) / 2))) := by
    intro h hh
    dsimp only [gaussInt]
    have hsp := (measurePreserving_splitMeasEquiv d).symm.lintegral_comp_emb
      (splitMeasEquiv d).symm.measurableEmbedding
      (fun x : E d => h (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2))))
    rw [← hsp]
    have hm_prod : Measurable (fun p : ℝ × E' d =>
        h (p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + ‖p.2‖ ^ 2)))) := by
      have h1 : Measurable (fun p : ℝ × E' d => p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) := by
        fun_prop
      have h2 : Measurable (fun p : ℝ × E' d =>
          ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + ‖p.2‖ ^ 2)))) := by
        fun_prop
      exact (hh.comp h1).mul h2
    have hcongr1 : ∫⁻ p : ℝ × E' d,
        h (((splitMeasEquiv d).symm p) 0 / ‖(splitMeasEquiv d).symm p‖) *
          ENNReal.ofReal (Real.exp (-(‖(splitMeasEquiv d).symm p‖ ^ 2))) =
        ∫⁻ p : ℝ × E' d,
          h (p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + ‖p.2‖ ^ 2))) := by
      refine lintegral_congr fun ⟨a, y⟩ => ?_
      rw [apply_zero_splitMeasEquiv_symm, norm_splitMeasEquiv_symm,
        Real.sq_sqrt (by positivity)]
    rw [hcongr1, Measure.volume_eq_prod, lintegral_prod_symm _ hm_prod.aemeasurable]
    have hinner : ∀ y : E' d, y ≠ 0 →
        ∫⁻ a : ℝ, h (a / Real.sqrt (a ^ 2 + ‖y‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-(a ^ 2 + ‖y‖ ^ 2))) =
          ∫⁻ s : ℝ, h (s / Real.sqrt (1 + s ^ 2)) *
            ENNReal.ofReal (‖y‖ * Real.exp (-(‖y‖ ^ 2 * (1 + s ^ 2)))) := by
      intro y hy
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmul := lintegral_comp_mul_pos hypos (fun a : ℝ =>
        h (a / Real.sqrt (a ^ 2 + ‖y‖ ^ 2)) * ENNReal.ofReal (Real.exp (-(a ^ 2 + ‖y‖ ^ 2))))
      have hinv : ENNReal.ofReal ‖y‖ * ENNReal.ofReal ‖y‖⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hypos.le, mul_inv_cancel₀ hypos.ne', ENNReal.ofReal_one]
      have hmul' : ∫⁻ a : ℝ, h (a / Real.sqrt (a ^ 2 + ‖y‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-(a ^ 2 + ‖y‖ ^ 2))) =
          ENNReal.ofReal ‖y‖ * ∫⁻ s : ℝ,
            h (‖y‖ * s / Real.sqrt ((‖y‖ * s) ^ 2 + ‖y‖ ^ 2)) *
              ENNReal.ofReal (Real.exp (-((‖y‖ * s) ^ 2 + ‖y‖ ^ 2))) := by
        rw [hmul, ← mul_assoc, hinv, one_mul]
      rw [hmul', ← lintegral_const_mul' (ENNReal.ofReal ‖y‖) _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun s => ?_
      have harg : ‖y‖ * s / Real.sqrt ((‖y‖ * s) ^ 2 + ‖y‖ ^ 2) = s / Real.sqrt (1 + s ^ 2) := by
        have hfac : (‖y‖ * s) ^ 2 + ‖y‖ ^ 2 = ‖y‖ ^ 2 * (1 + s ^ 2) := by ring
        rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hypos.le,
          mul_div_mul_left _ _ hypos.ne']
      have hexp : (‖y‖ * s) ^ 2 + ‖y‖ ^ 2 = ‖y‖ ^ 2 * (1 + s ^ 2) := by ring
      rw [harg, hexp, mul_left_comm, ← ENNReal.ofReal_mul hypos.le]
    have hzero' : volume ({(0 : E' d)} : Set (E' d)) = 0 := by
      have : Nontrivial (E' d) := by
        refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
        intro h0
        have := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
        simp at this
      exact measure_singleton 0
    have hae : ∀ᵐ y : E' d ∂volume,
        (∫⁻ a : ℝ, h (a / Real.sqrt (a ^ 2 + ‖y‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-(a ^ 2 + ‖y‖ ^ 2)))) =
          ∫⁻ s : ℝ, h (s / Real.sqrt (1 + s ^ 2)) *
            ENNReal.ofReal (‖y‖ * Real.exp (-(‖y‖ ^ 2 * (1 + s ^ 2)))) := by
      filter_upwards [compl_mem_ae_iff.mpr hzero'] with y hy
      exact hinner y hy
    rw [lintegral_congr_ae hae]
    have hm_swap : Measurable (fun p : E' d × ℝ =>
        h (p.2 / Real.sqrt (1 + p.2 ^ 2)) *
          ENNReal.ofReal (‖p.1‖ * Real.exp (-(‖p.1‖ ^ 2 * (1 + p.2 ^ 2))))) := by
      have h1 : Measurable (fun p : E' d × ℝ => p.2 / Real.sqrt (1 + p.2 ^ 2)) := by fun_prop
      have h2 : Measurable (fun p : E' d × ℝ =>
          ENNReal.ofReal (‖p.1‖ * Real.exp (-(‖p.1‖ ^ 2 * (1 + p.2 ^ 2))))) := by fun_prop
      exact (hh.comp h1).mul h2
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    have hscale : ∀ s : ℝ,
        ∫⁻ y : E' d, h (s / Real.sqrt (1 + s ^ 2)) *
            ENNReal.ofReal (‖y‖ * Real.exp (-(‖y‖ ^ 2 * (1 + s ^ 2)))) =
          JE' * (h (s / Real.sqrt (1 + s ^ 2)) *
            ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d : ℝ) + 1) / 2)))) := by
      intro s
      have hm_y : Measurable (fun y : E' d =>
          ENNReal.ofReal (‖y‖ * Real.exp (-(‖y‖ ^ 2 * (1 + s ^ 2))))) := by fun_prop
      rw [lintegral_const_mul _ hm_y]
      set a : ℝ := (Real.sqrt (1 + s ^ 2))⁻¹
      have ha_pos : 0 < a := by positivity
      have hsc := lintegral_comp_smul_pos (F := E' d) (μ := volume) ha_pos
        (fun y : E' d => ENNReal.ofReal (‖y‖ * Real.exp (-(‖y‖ ^ 2 * (1 + s ^ 2)))))
      have hdim : Module.finrank ℝ (E' d) = d := by simp [E']
      rw [hdim] at hsc
      have hinv : ENNReal.ofReal (a ^ d) * ENNReal.ofReal (a ^ d)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (pow_nonneg ha_pos.le d),
          mul_inv_cancel₀ (pow_ne_zero d ha_pos.ne'), ENNReal.ofReal_one]
      have hy_int : ∫⁻ y : E' d, ENNReal.ofReal (‖y‖ * Real.exp (-(‖y‖ ^ 2 * (1 + s ^ 2)))) =
          ENNReal.ofReal (a ^ d) *
            ∫⁻ z : E' d, ENNReal.ofReal (‖a • z‖ * Real.exp (-(‖a • z‖ ^ 2 * (1 + s ^ 2)))) := by
        rw [hsc, ← mul_assoc, hinv, one_mul]
      rw [hy_int]
      have hsimp : ∀ z : E' d,
          ENNReal.ofReal (‖a • z‖ * Real.exp (-(‖a • z‖ ^ 2 * (1 + s ^ 2)))) =
            ENNReal.ofReal a * ENNReal.ofReal (‖z‖ * Real.exp (-(‖z‖ ^ 2))) := by
        intro z
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, mul_pow]
        have ha2 : a ^ 2 * (1 + s ^ 2) = 1 := by
          dsimp only [a]
          rw [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)]
          exact inv_mul_cancel₀ (by positivity)
        have hre : a * ‖z‖ * Real.exp (-(a ^ 2 * ‖z‖ ^ 2 * (1 + s ^ 2))) =
            a * (‖z‖ * Real.exp (-(‖z‖ ^ 2))) := by
          have : a ^ 2 * ‖z‖ ^ 2 * (1 + s ^ 2) = ‖z‖ ^ 2 := by
            calc a ^ 2 * ‖z‖ ^ 2 * (1 + s ^ 2) = (a ^ 2 * (1 + s ^ 2)) * ‖z‖ ^ 2 := by ring
              _ = ‖z‖ ^ 2 := by rw [ha2, one_mul]
          rw [this]; ring
        rw [hre, ENNReal.ofReal_mul ha_pos.le]
      simp_rw [hsimp]
      rw [lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top]
      have hapow : ENNReal.ofReal (a ^ d) * ENNReal.ofReal a =
          ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d : ℝ) + 1) / 2))) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg ha_pos.le d)]
        congr 1
        dsimp only [a]
        rw [← pow_succ, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity)]
        congr 1
        push_cast
        ring
      dsimp only [JE']
      calc
        h (s / Real.sqrt (1 + s ^ 2)) *
            (ENNReal.ofReal (a ^ d) *
              (ENNReal.ofReal a * ∫⁻ z : E' d, ENNReal.ofReal (‖z‖ * Real.exp (-(‖z‖ ^ 2)))))
            = (∫⁻ z : E' d, ENNReal.ofReal (‖z‖ * Real.exp (-(‖z‖ ^ 2)))) *
              (h (s / Real.sqrt (1 + s ^ 2)) * (ENNReal.ofReal (a ^ d) * ENNReal.ofReal a)) := by
              ring
        _ = (∫⁻ z : E' d, ENNReal.ofReal (‖z‖ * Real.exp (-(‖z‖ ^ 2)))) *
              (h (s / Real.sqrt (1 + s ^ 2)) *
                ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d : ℝ) + 1) / 2)))) := by
              rw [hapow]
    simp_rw [hscale]
    have hJE_ne_top : JE' ≠ ⊤ := by
      have hnorm : Integrable (fun y : E' d => ‖y‖ * Real.exp (-(‖y‖ ^ 2))) volume := by
        have : Nontrivial (E' d) := by
          refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
          intro h0
          have := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
          simp at this
        rw [integrable_fun_norm_addHaar (μ := (volume : Measure (E' d)))
          (f := fun r : ℝ => r * Real.exp (-(r ^ 2)))]
        have hdim' : Module.finrank ℝ (E' d) - 1 = d - 1 := by simp [E']
        rw [hdim']
        have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (d : ℝ))
          (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
        refine (h.integrableOn).congr_fun (fun r hr => ?_) measurableSet_Ioi
        simp only [smul_eq_mul, Real.rpow_natCast, neg_one_mul]
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have hlt : JE' < ⊤ := lt_of_le_of_lt
        (lintegral_mono fun y => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)) hnorm.2
      exact hlt.ne
    rw [lintegral_const_mul' JE' _ hJE_ne_top]
  -- Step 3: Compare h = g and h = 1, cancel Id and JE'.
  have hEq_g : (∫⁻ w : S d, g (w.1 0) ∂(muSphere d)) * Id =
      JE' * ∫⁻ t in Ioo (0 : ℝ) 2, g (1 - t ^ 2 / 2) * ENNReal.ofReal (Adens d t) := by
    rw [← hLHS g hg, hRHS g hg, lintegral_phiMap_change hd g]
  have hEq_1 : muSphere d Set.univ * Id = JE' * ENNReal.ofReal (Afunc d 2) := by
    have h1 := hLHS (fun _ => 1) measurable_const
    have h2 := hRHS (fun _ => 1) measurable_const
    rw [lintegral_one] at h1
    rw [← h1, h2, lintegral_phiMap_change hd (fun _ => 1)]
    congr 1
    simp only [one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_Adens hd 0 2).1.mono_set Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Adens_nonneg ht.1.le ht.2.le)]
    congr 1
    unfold Afunc
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  obtain ⟨hId_pos, hId_lt⟩ := lintegral_exp_neg_sq_mul_pow_pos_lt_top d
  have hA2_pos : 0 < Afunc d 2 := Afunc_pos hd (by norm_num) le_rfl
  have hA2_ne0 : ENNReal.ofReal (Afunc d 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hA2_pos).ne'
  have hJE_pos : 0 < JE' := by
    by_contra h0
    have hJE0 : JE' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hJE0, zero_mul] at hEq_1
    have hpos : 0 < muSphere d Set.univ * Id := ENNReal.mul_pos (muSphere_univ_pos d).ne' hId_pos.ne'
    exact hpos.ne' hEq_1
  have hJE_ne_top : JE' ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_mul hA2_ne0] at hEq_1
    have hne : muSphere d Set.univ * Id ≠ ⊤ :=
      ENNReal.mul_ne_top (muSphere_univ_ne_top d) hId_lt.ne
    exact hne hEq_1
  -- Solve for ∫⁻ w, g (w 0) ∂sigma d
  unfold sigma
  rw [lintegral_smul_measure, smul_eq_mul]
  -- Multiply both sides by (muSphere univ * Id * ofReal (Afunc d 2))? Even simpler: solve directly!
  have hJE_div : (muSphere d Set.univ)⁻¹ * (JE' * Id⁻¹) = (ENNReal.ofReal (Afunc d 2))⁻¹ := by
    have h1 : muSphere d Set.univ * Id * (ENNReal.ofReal (Afunc d 2))⁻¹ = JE' := by
      rw [hEq_1, mul_assoc, ENNReal.mul_inv_cancel hA2_ne0 ENNReal.ofReal_ne_top, mul_one]
    have h2 : JE' * Id⁻¹ = muSphere d Set.univ * (ENNReal.ofReal (Afunc d 2))⁻¹ := by
      rw [← h1]
      calc
        muSphere d Set.univ * Id * (ENNReal.ofReal (Afunc d 2))⁻¹ * Id⁻¹
            = muSphere d Set.univ * (Id * Id⁻¹) * (ENNReal.ofReal (Afunc d 2))⁻¹ := by ring
        _ = muSphere d Set.univ * (ENNReal.ofReal (Afunc d 2))⁻¹ := by
            rw [ENNReal.mul_inv_cancel hId_pos.ne' hId_lt.ne, mul_one]
    rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel (muSphere_univ_pos d).ne' (muSphere_univ_ne_top d),
      one_mul]
  have hmu_g : ∫⁻ w : S d, g (w.1 0) ∂(muSphere d) =
      (JE' * Id⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 2, g (1 - t ^ 2 / 2) * ENNReal.ofReal (Adens d t) := by
    calc
      ∫⁻ w : S d, g (w.1 0) ∂(muSphere d)
          = ((∫⁻ w : S d, g (w.1 0) ∂(muSphere d)) * Id) * Id⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hId_pos.ne' hId_lt.ne, mul_one]
      _ = (JE' * ∫⁻ t in Ioo (0 : ℝ) 2, g (1 - t ^ 2 / 2) * ENNReal.ofReal (Adens d t)) * Id⁻¹ := by
            rw [hEq_g]
      _ = (JE' * Id⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 2, g (1 - t ^ 2 / 2) * ENNReal.ofReal (Adens d t) := by
            ring
  rw [hmu_g, ← mul_assoc, hJE_div]

/-- Exact radial `lintegral` formula on the unit sphere `S d` around any center `z : S d`. -/
theorem lintegral_dist_sphere {d : ℕ} (hd : 2 ≤ d) (z : S d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : S d, f (dist w.1 z.1) ∂(sigma d) =
      (ENNReal.ofReal (Afunc d 2))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 2, f t * ENNReal.ofReal (Adens d t) := by
  let T := householderIso z
  have hmp := measurePreserving_sphereIsoEquiv_sigma T
  have hcomp := hmp.lintegral_comp_emb (sphereIsoEquiv T).measurableEmbedding
    (fun w : S d => f (dist w.1 z.1))
  rw [← hcomp]
  have hdist : ∀ w : S d, dist (sphereIsoEquiv T w).1 z.1 = Real.sqrt (2 - 2 * w.1 0) := by
    intro w
    change dist (T w.1) z.1 = _
    rw [← householderIso_apply_e0 z]
    change dist (T w.1) (T (e0 d).1) = _
    rw [T.isometry.dist_eq, dist_eq_norm]
    have hsq : ‖w.1 - (e0 d).1‖ ^ 2 = 2 - 2 * w.1 0 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp w.2,
        mem_sphere_zero_iff_norm.mp (e0 d).2]
      have hinn : inner ℝ w.1 (e0 d).1 = w.1 0 := by
        simp [e0, EuclideanSpace.inner_single_right]
      rw [hinn]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hfun : ∫⁻ w : S d, f (dist (sphereIsoEquiv T w).1 z.1) ∂(sigma d) =
      ∫⁻ w : S d, f (Real.sqrt (2 - 2 * w.1 0)) ∂(sigma d) :=
    lintegral_congr fun w => congrArg f (hdist w)
  change ∫⁻ w : S d, f (dist (sphereIsoEquiv T w).1 z.1) ∂(sigma d) = _
  rw [hfun]
  have hg : Measurable (fun u : ℝ => f (Real.sqrt (2 - 2 * u))) := by
    exact hf.comp (by fun_prop)
  rw [lintegral_coord0_sigma hd hg]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have harg : Real.sqrt (2 - 2 * (1 - t ^ 2 / 2)) = t := by
    have : 2 - 2 * (1 - t ^ 2 / 2) = t ^ 2 := by ring
    rw [this, Real.sqrt_sq ht.1.le]
  rw [harg]

/-! ### Corollaries of the Exact Radial Formula: Cap Measures & Radial Integrals -/

lemma sigma_closedCap {d : ℕ} (hd : 2 ≤ d) (z : S d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    sigma d {w : S d | dist w.1 z.1 ≤ r} = ENNReal.ofReal (Afunc d r / Afunc d 2) := by
  have hmeas : MeasurableSet {w : S d | dist w.1 z.1 ≤ r} :=
    measurableSet_le (continuous_subtype_val.dist continuous_const).measurable measurable_const
  rw [← lintegral_indicator_one hmeas]
  have hind : ∫⁻ w : S d, Set.indicator {w : S d | dist w.1 z.1 ≤ r} (1 : S d → ℝ≥0∞) w ∂(sigma d) =
      ∫⁻ w : S d, Set.indicator (Iic r) (fun _ => (1 : ℝ≥0∞)) (dist w.1 z.1) ∂(sigma d) := by
    refine lintegral_congr fun w => ?_
    by_cases h : dist w.1 z.1 ≤ r <;> simp [h]
  rw [hind, lintegral_dist_sphere hd z (measurable_const.indicator measurableSet_Iic)]
  have hA2 : 0 < Afunc d 2 := Afunc_pos hd (by norm_num) le_rfl
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hA2.le), ENNReal.ofReal_inv_of_pos hA2]
  congr 1
  have hset : ∫⁻ t in Ioo (0 : ℝ) 2,
      Set.indicator (Iic r) (fun _ => (1 : ℝ≥0∞)) t * ENNReal.ofReal (Adens d t) =
      ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (Adens d t) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ r := compl_mem_ae_iff.mpr (measure_singleton r)
    filter_upwards [hne] with t ht
    by_cases h0 : 0 < t
    · by_cases hlt : t < r
      · have ht2 : t < 2 := lt_of_lt_of_le hlt hr2
        simp [h0, hlt, ht2, hlt.le]
      · have hnotle : ¬ t ≤ r := fun h => hlt (lt_of_le_of_ne h ht)
        by_cases ht2 : t < 2 <;> simp [h0, hlt, ht2, hnotle]
    · simp [h0]
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_Adens hd 0 r).1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Adens_nonneg ht.1.le (ht.2.le.trans hr2))]
  congr 1
  unfold Afunc
  rw [intervalIntegral.integral_of_le hr0, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma sigma_openCap {d : ℕ} (hd : 2 ≤ d) (z : S d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    sigma d {w : S d | dist w.1 z.1 < r} = ENNReal.ofReal (Afunc d r / Afunc d 2) := by
  have hmeas : MeasurableSet {w : S d | dist w.1 z.1 < r} :=
    measurableSet_lt (continuous_subtype_val.dist continuous_const).measurable measurable_const
  rw [← lintegral_indicator_one hmeas]
  have hind : ∫⁻ w : S d, Set.indicator {w : S d | dist w.1 z.1 < r} (1 : S d → ℝ≥0∞) w ∂(sigma d) =
      ∫⁻ w : S d, Set.indicator (Iio r) (fun _ => (1 : ℝ≥0∞)) (dist w.1 z.1) ∂(sigma d) := by
    refine lintegral_congr fun w => ?_
    by_cases h : dist w.1 z.1 < r <;> simp [h]
  rw [hind, lintegral_dist_sphere hd z (measurable_const.indicator measurableSet_Iio)]
  have hA2 : 0 < Afunc d 2 := Afunc_pos hd (by norm_num) le_rfl
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hA2.le), ENNReal.ofReal_inv_of_pos hA2]
  congr 1
  have hset : ∫⁻ t in Ioo (0 : ℝ) 2,
      Set.indicator (Iio r) (fun _ => (1 : ℝ≥0∞)) t * ENNReal.ofReal (Adens d t) =
      ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (Adens d t) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases h0 : 0 < t
    · by_cases hlt : t < r
      · have ht2 : t < 2 := lt_of_lt_of_le hlt hr2
        simp [h0, hlt, ht2]
      · by_cases ht2 : t < 2 <;> simp [h0, hlt, ht2]
    · simp [h0]
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_Adens hd 0 r).1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Adens_nonneg ht.1.le (ht.2.le.trans hr2))]
  congr 1
  unfold Afunc
  rw [intervalIntegral.integral_of_le hr0, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma sigma_annulus {d : ℕ} (hd : 2 ≤ d) (z : S d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2) :
    sigma d {w : S d | a ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b} =
      ENNReal.ofReal ((Afunc d b - Afunc d a) / Afunc d 2) := by
  have hle : {w : S d | a ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b} =
      {w : S d | dist w.1 z.1 ≤ b} \ {w : S d | dist w.1 z.1 < a} := by
    ext w; simp [not_lt, and_comm]
  have hsub : {w : S d | dist w.1 z.1 < a} ⊆ {w : S d | dist w.1 z.1 ≤ b} :=
    fun w hw => (lt_of_lt_of_le hw hab).le
  have hmeas : MeasurableSet {w : S d | dist w.1 z.1 < a} :=
    measurableSet_lt (continuous_subtype_val.dist continuous_const).measurable measurable_const
  have hA0 : 0 ≤ Afunc d a := by
    unfold Afunc
    exact intervalIntegral.integral_nonneg ha0 fun t ht => Adens_nonneg ht.1 (ht.2.trans (hab.trans hb2))
  rw [hle, measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top _ _),
    sigma_closedCap hd z (ha0.trans hab) hb2, sigma_openCap hd z ha0 (hab.trans hb2),
    ← ENNReal.ofReal_sub _ (div_nonneg hA0 (Afunc_pos hd (by norm_num) le_rfl).le)]
  congr 1
  ring

lemma integral_dist_annulus_sphere {d : ℕ} (hd : 2 ≤ d) (z : S d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hf_int : IntervalIntegrable (fun t => f t * Adens d t) volume a b) :
    ∫ w in {w : S d | a ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b}, f (dist w.1 z.1) ∂(sigma d) =
      (∫ t in a..b, f t * Adens d t) / Afunc d 2 := by
  have hS : MeasurableSet {w : S d | a ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b} :=
    (measurableSet_le measurable_const (continuous_subtype_val.dist continuous_const).measurable).inter
      (measurableSet_le (continuous_subtype_val.dist continuous_const).measurable measurable_const)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem hS fun w hw => hf_nn _ hw)
    ((hf_meas.comp (continuous_subtype_val.dist continuous_const).measurable).aestronglyMeasurable)]
  rw [← lintegral_indicator hS]
  have hind : ∫⁻ w : S d, Set.indicator {w : S d | a ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b}
      (fun w => ENNReal.ofReal (f (dist w.1 z.1))) w ∂(sigma d) =
      ∫⁻ w : S d, Set.indicator (Icc a b) (ENNReal.ofReal ∘ f) (dist w.1 z.1) ∂(sigma d) := by
    refine lintegral_congr fun w => ?_
    by_cases h : a ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b <;> simp [h, mem_Icc]
  rw [hind, lintegral_dist_sphere hd z
    ((ENNReal.measurable_ofReal.comp hf_meas).indicator measurableSet_Icc)]
  have hset : ∫⁻ t in Ioo (0 : ℝ) 2,
      Set.indicator (Icc a b) (ENNReal.ofReal ∘ f) t * ENNReal.ofReal (Adens d t) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (f t * Adens d t) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ a ∧ t ≠ b ∧ t ≠ 0 ∧ t ≠ 2 := by
      have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ a := compl_mem_ae_iff.mpr (measure_singleton a)
      have h2 : ∀ᵐ t : ℝ ∂volume, t ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
      have h3 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      have h4 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := compl_mem_ae_iff.mpr (measure_singleton 2)
      filter_upwards [h1, h2, h3, h4] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    filter_upwards [hne] with t ⟨hta, htb, ht0, ht2⟩
    by_cases hmem : t ∈ Ioo a b
    · have hmem02 : t ∈ Ioo (0 : ℝ) 2 := ⟨lt_of_le_of_lt ha0 hmem.1, lt_of_lt_of_le hmem.2 hb2⟩
      have hmemIcc : t ∈ Icc a b := ⟨hmem.1.le, hmem.2.le⟩
      have hmemIoc : t ∈ Ioc a b := ⟨hmem.1, hmem.2.le⟩
      simp only [indicator_of_mem hmem02, indicator_of_mem hmemIcc, indicator_of_mem hmemIoc,
        Function.comp_apply]
      rw [← ENNReal.ofReal_mul (hf_nn t hmemIcc)]
    · have hnotIcc : t ∉ Icc a b := fun h => hmem ⟨lt_of_le_of_ne h.1 hta.symm, lt_of_le_of_ne h.2 htb⟩
      have hnotIoc : t ∉ Ioc a b := fun h => hmem ⟨h.1, lt_of_le_of_ne h.2 htb⟩
      by_cases h02 : t ∈ Ioo (0 : ℝ) 2 <;> simp [h02, hnotIcc, hnotIoc]
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hf_int.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => mul_nonneg (hf_nn t ⟨ht.1.le, ht.2⟩)
      (Adens_nonneg (ha0.trans ht.1.le) (ht.2.trans hb2)))]
  have hA2 : 0 < Afunc d 2 := Afunc_pos hd (by norm_num) le_rfl
  rw [← ENNReal.ofReal_inv_of_pos hA2, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA2.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hA2.le)
      (setIntegral_nonneg measurableSet_Ioc fun t ht =>
        mul_nonneg (hf_nn t ⟨ht.1.le, ht.2⟩)
          (Adens_nonneg (ha0.trans ht.1.le) (ht.2.trans hb2)))),
    ← intervalIntegral.integral_of_le hab, inv_mul_eq_div]


end GeoLogCrit

end
