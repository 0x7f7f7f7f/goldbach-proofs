import Conjectures.EdgePublic.GeoLogarithmicCriticalCount.SphereMeasure

noncomputable section

namespace GeoLogCrit

open scoped BigOperators ENNReal NNReal Pointwise
open Set Filter Topology MeasureTheory Metric

/-! ### Part 2: Rescaled Configuration Setup, Packing, and Shell Bounds -/

def Vvol (d : ℕ) (R t : ℝ) : ℝ :=
  R ^ d * Afunc d (t / R)

lemma Vvol_eq_integral {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    Vvol d R t = ∫ u in (0 : ℝ)..t, u ^ (d - 1) * (1 - u ^ 2 / (4 * R ^ 2)) ^ (((d : ℝ) - 2) / 2) := by
  unfold Vvol Afunc Adens
  have hsub := intervalIntegral.inv_smul_integral_comp_div (f := fun s : ℝ =>
    s ^ (d - 1) * (1 - s ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) (a := (0 : ℝ)) (b := t) R
  rw [zero_div, smul_eq_mul] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hpow : R ^ d * R⁻¹ * (u / R) ^ (d - 1) = u ^ (d - 1) := by
    rw [div_pow]
    have hRd : R ^ d = R ^ (d - 1) * R := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hRd]
    have hRn : R ≠ 0 := hR.ne'
    have hRpn : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hRn
    field_simp
  have harg : (u / R) ^ 2 / 4 = u ^ 2 / (4 * R ^ 2) := by
    rw [div_pow]; ring
  rw [← mul_assoc, ← mul_assoc, hpow, harg]

lemma Vvol_two_R {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Vvol d R (2 * R) = R ^ d * Afunc d 2 := by
  unfold Vvol
  rw [mul_div_cancel_right₀ 2 hR.ne']

lemma Vvol_le_pow_div {d : ℕ} (hd : 2 ≤ d) {R t : ℝ} (hR : 0 < R) (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * R) :
    Vvol d R t ≤ t ^ d / (d : ℝ) := by
  unfold Vvol
  have htR : t / R ≤ 2 := (div_le_iff₀ hR).mpr ht2
  have hA := Afunc_le_pow_div hd (div_nonneg ht0 hR.le) htR
  calc
    R ^ d * Afunc d (t / R) ≤ R ^ d * ((t / R) ^ d / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hA (pow_nonneg hR.le d)
    _ = t ^ d / (d : ℝ) := by
      rw [div_pow]
      have hRpn : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
      field_simp

lemma cA_mul_pow_le_Vvol {d : ℕ} (hd : 2 ≤ d) {R t : ℝ} (hR : 0 < R) (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * R) :
    cA d * t ^ d ≤ Vvol d R t := by
  unfold Vvol
  have htR : t / R ≤ 2 := (div_le_iff₀ hR).mpr ht2
  have hA := cA_mul_pow_le_Afunc hd (div_nonneg ht0 hR.le) htR
  calc
    cA d * t ^ d = R ^ d * (cA d * (t / R) ^ d) := by
      rw [div_pow]
      have hRpn : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
      field_simp
    _ ≤ R ^ d * Afunc d (t / R) := mul_le_mul_of_nonneg_left hA (pow_nonneg hR.le d)

lemma Vvol_pos {d : ℕ} (hd : 2 ≤ d) {R t : ℝ} (hR : 0 < R) (ht0 : 0 < t) (ht2 : t ≤ 2 * R) :
    0 < Vvol d R t :=
  lt_of_lt_of_le (mul_pos (cA_pos hd) (pow_pos ht0 d)) (cA_mul_pow_le_Vvol hd hR ht0.le ht2)

lemma pow_div_sub_Vvol_le {d : ℕ} (hd : 2 ≤ d) {R t : ℝ} (hR : 0 < R) (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * R) :
    0 ≤ t ^ d / (d : ℝ) - Vvol d R t ∧
      t ^ d / (d : ℝ) - Vvol d R t ≤ (d : ℝ) / (8 * ((d : ℝ) + 2)) * t ^ (d + 2) / R ^ 2 := by
  have htR : t / R ≤ 2 := (div_le_iff₀ hR).mpr ht2
  obtain ⟨h1, h2⟩ := pow_div_sub_Afunc_le hd (div_nonneg ht0 hR.le) htR
  have hRpn : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have heq : t ^ d / (d : ℝ) - Vvol d R t = R ^ d * ((t / R) ^ d / (d : ℝ) - Afunc d (t / R)) := by
    unfold Vvol; rw [div_pow]; field_simp
  refine ⟨by rw [heq]; exact mul_nonneg (pow_nonneg hR.le d) h1, ?_⟩
  rw [heq]
  calc
    R ^ d * ((t / R) ^ d / (d : ℝ) - Afunc d (t / R))
        ≤ R ^ d * ((d : ℝ) / (8 * ((d : ℝ) + 2)) * (t / R) ^ (d + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hR.le d)
    _ = (d : ℝ) / (8 * ((d : ℝ) + 2)) * t ^ (d + 2) / R ^ 2 := by
          rw [div_pow, pow_add R d 2]
          field_simp

lemma Vvol_mono {d : ℕ} (hd : 2 ≤ d) {R a b : ℝ} (hR : 0 < R)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * R) :
    Vvol d R a ≤ Vvol d R b := by
  unfold Vvol
  exact mul_le_mul_of_nonneg_left
    (Afunc_mono hd (div_nonneg ha0 hR.le) (div_le_div_of_nonneg_right hab hR.le)
      ((div_le_iff₀ hR).mpr hb2))
    (pow_nonneg hR.le d)

lemma Vvol_sub_le {d : ℕ} (hd : 2 ≤ d) {R a b : ℝ} (hR : 0 < R)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * R) :
    Vvol d R b - Vvol d R a ≤ (b - a) * b ^ (d - 1) := by
  unfold Vvol Afunc
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_Adens hd 0 (b / R)) (intervalIntegrable_Adens hd 0 (a / R))]
  have haR : 0 ≤ a / R := div_nonneg ha0 hR.le
  have habR : a / R ≤ b / R := div_le_div_of_nonneg_right hab hR.le
  have hbR : b / R ≤ 2 := (div_le_iff₀ hR).mpr hb2
  have hle : ∫ t in (a / R)..(b / R), Adens d t ≤
      ∫ _t in (a / R)..(b / R), (b / R) ^ (d - 1) := by
    refine intervalIntegral.integral_mono_on habR
      (intervalIntegrable_Adens hd _ _) intervalIntegrable_const fun t ht => ?_
    calc
      Adens d t ≤ t ^ (d - 1) := Adens_le_pow hd (haR.trans ht.1) (ht.2.trans hbR)
      _ ≤ (b / R) ^ (d - 1) := pow_le_pow_left₀ (haR.trans ht.1) ht.2 _
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  calc
    R ^ d * ∫ t in (a / R)..(b / R), Adens d t
        ≤ R ^ d * ((b / R - a / R) * (b / R) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hR.le d)
    _ = (b - a) * b ^ (d - 1) := by
          rw [div_pow]
          have hRd : R ^ d = R ^ (d - 1) * R := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hRd]
          have hRn : R ≠ 0 := hR.ne'
          have hRpn : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hRn
          field_simp

lemma sigma_rescaled_closedCap {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (z : S d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * R) :
    sigma d {w : S d | R * dist w.1 z.1 ≤ t} = ENNReal.ofReal (Vvol d R t / Vvol d R (2 * R)) := by
  have hset : {w : S d | R * dist w.1 z.1 ≤ t} = {w : S d | dist w.1 z.1 ≤ t / R} := by
    ext w; simp [le_div_iff₀' hR]
  rw [hset, sigma_closedCap hd z (div_nonneg ht0 hR.le) ((div_le_iff₀ hR).mpr ht2)]
  congr 1
  rw [Vvol_two_R hR]
  unfold Vvol
  have hRpn : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  exact (mul_div_mul_left _ _ hRpn).symm

lemma sigma_rescaled_openCap {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (z : S d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * R) :
    sigma d {w : S d | R * dist w.1 z.1 < t} = ENNReal.ofReal (Vvol d R t / Vvol d R (2 * R)) := by
  have hset : {w : S d | R * dist w.1 z.1 < t} = {w : S d | dist w.1 z.1 < t / R} := by
    ext w; simp [lt_div_iff₀' hR]
  rw [hset, sigma_openCap hd z (div_nonneg ht0 hR.le) ((div_le_iff₀ hR).mpr ht2)]
  congr 1
  rw [Vvol_two_R hR]
  unfold Vvol
  have hRpn : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  exact (mul_div_mul_left _ _ hRpn).symm

lemma sigma_rescaled_annulus {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (z : S d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * R) :
    sigma d {w : S d | a ≤ R * dist w.1 z.1 ∧ R * dist w.1 z.1 ≤ b} =
      ENNReal.ofReal ((Vvol d R b - Vvol d R a) / Vvol d R (2 * R)) := by
  have hset : {w : S d | a ≤ R * dist w.1 z.1 ∧ R * dist w.1 z.1 ≤ b} =
      {w : S d | a / R ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b / R} := by
    ext w; simp [div_le_iff₀' hR, le_div_iff₀' hR]
  rw [hset, sigma_annulus hd z (div_nonneg ha0 hR.le) (div_le_div_of_nonneg_right hab hR.le)
    ((div_le_iff₀ hR).mpr hb2)]
  congr 1
  rw [Vvol_two_R hR]
  unfold Vvol
  rw [← mul_sub]
  have hRpn : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  exact (mul_div_mul_left _ _ hRpn).symm

lemma integral_rescaled_annulus {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (z : S d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * R)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ u ∈ Icc a b, 0 ≤ f u)
    (hf_int : IntervalIntegrable
      (fun u => f u * (u ^ (d - 1) * (1 - u ^ 2 / (4 * R ^ 2)) ^ (((d : ℝ) - 2) / 2))) volume a b) :
    ∫ w in {w : S d | a ≤ R * dist w.1 z.1 ∧ R * dist w.1 z.1 ≤ b}, f (R * dist w.1 z.1) ∂(sigma d) =
      (∫ u in a..b, f u * (u ^ (d - 1) * (1 - u ^ 2 / (4 * R ^ 2)) ^ (((d : ℝ) - 2) / 2))) /
        Vvol d R (2 * R) := by
  have hset : {w : S d | a ≤ R * dist w.1 z.1 ∧ R * dist w.1 z.1 ≤ b} =
      {w : S d | a / R ≤ dist w.1 z.1 ∧ dist w.1 z.1 ≤ b / R} := by
    ext w; simp [div_le_iff₀' hR, le_div_iff₀' hR]
  rw [hset]
  have hfn_meas : Measurable (fun t : ℝ => f (R * t)) := hf_meas.comp (measurable_const.mul measurable_id)
  have hfn_nn : ∀ t ∈ Icc (a / R) (b / R), 0 ≤ f (R * t) := fun t ht =>
    hf_nn (R * t) ⟨(div_le_iff₀' hR).mp ht.1, (le_div_iff₀' hR).mp ht.2⟩
  have hfn_int : IntervalIntegrable (fun t => f (R * t) * Adens d t) volume (a / R) (b / R) := by
    have hscaled : IntervalIntegrable (fun u : ℝ =>
        (R ^ (d - 1))⁻¹ * (f u * (u ^ (d - 1) * (1 - u ^ 2 / (4 * R ^ 2)) ^ (((d : ℝ) - 2) / 2))))
        volume a b := hf_int.const_mul _
    have hcomp := hscaled.comp_mul_left (c := R)
    have hlim1 : R * (a / R) = a := mul_div_cancel₀ a hR.ne'
    have hlim2 : R * (b / R) = b := mul_div_cancel₀ b hR.ne'
    have hcomp' : IntervalIntegrable (fun t : ℝ =>
        (R ^ (d - 1))⁻¹ * (f (R * t) *
          ((R * t) ^ (d - 1) * (1 - (R * t) ^ 2 / (4 * R ^ 2)) ^ (((d : ℝ) - 2) / 2))))
        volume (a / R) (b / R) := by
      simpa only [div_eq_mul_inv, mul_comm R⁻¹] using
        (hscaled.comp_mul_left (c := R))
    refine hcomp'.congr fun t _ => ?_
    unfold Adens
    rw [mul_pow, mul_pow]
    have hR1 : R ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hR.ne'
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    have harg : R ^ 2 * t ^ 2 / (4 * R ^ 2) = t ^ 2 / 4 := by field_simp
    rw [harg]
    field_simp
  have hint := integral_dist_annulus_sphere hd z (div_nonneg ha0 hR.le)
    (div_le_div_of_nonneg_right hab hR.le) ((div_le_iff₀ hR).mpr hb2) hfn_meas hfn_nn hfn_int
  rw [hint, Vvol_two_R hR]
  have hsub := intervalIntegral.inv_smul_integral_comp_div
    (f := fun t => f (R * t) * Adens d t) (a := a) (b := b) R
  rw [← hsub]
  have hRn : R ≠ 0 := hR.ne'
  have hRdn : R ^ d ≠ 0 := pow_ne_zero d hRn
  have hR1 : R ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hRn
  have hRd : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hnum : R ^ d * (R⁻¹ • ∫ u in a..b, f (R * (u / R)) * Adens d (u / R)) =
      ∫ u in a..b, f u * (u ^ (d - 1) * (1 - u ^ 2 / (4 * R ^ 2)) ^ (((d : ℝ) - 2) / 2)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [mul_div_cancel₀ u hRn]
    unfold Adens
    rw [div_pow, show (u / R) ^ 2 / 4 = u ^ 2 / (4 * R ^ 2) by rw [div_pow]; ring, hRd]
    field_simp
  rw [← hnum]
  exact (mul_div_mul_left _ _ hRdn).symm

/-! ### Explicit Dimension-Only Constants and Truncated Kernel `kstar` -/

def VhalfLB (d : ℕ) : ℝ := cA d * (1 / 2 : ℝ) ^ d
def Csh (d : ℕ) : ℝ := (VhalfLB d)⁻¹
def C0 (d : ℕ) : ℝ := (VhalfLB d)⁻¹
def C1 (d : ℕ) : ℝ := ((d : ℝ) * VhalfLB d)⁻¹
def C2 (d : ℕ) : ℝ := C1 d * (3 : ℝ) ^ d / cA d
def Ctail (d : ℕ) : ℝ := (d : ℝ) * (2 : ℝ) ^ (d + 2) * C1 d * (3 : ℝ) ^ d
def Clip (d : ℕ) : ℝ := C1 d * (3 : ℝ) ^ d + Ctail d / 2
def Cup (d : ℕ) : ℝ := 1 + Clip d + C1 d * (3 : ℝ) ^ d + Ctail d / 2
def eps0 (d : ℕ) : ℝ :=
  min (1 / 4 : ℝ) ((cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1))) ^ ((1 : ℝ) / (d : ℝ)))
def Cdn (d : ℕ) : ℝ := C1 d * (2 : ℝ) ^ d * ((eps0 d) ^ d)⁻¹ + Clip d
def Cosc (d : ℕ) : ℝ := Cup d + Cdn d

lemma VhalfLB_pos {d : ℕ} (hd : 2 ≤ d) : 0 < VhalfLB d := by
  unfold VhalfLB; have := cA_pos hd; positivity

lemma Csh_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Csh d := inv_pos.mpr (VhalfLB_pos hd)
lemma C0_pos {d : ℕ} (hd : 2 ≤ d) : 0 < C0 d := inv_pos.mpr (VhalfLB_pos hd)
lemma C1_pos {d : ℕ} (hd : 2 ≤ d) : 0 < C1 d := by
  unfold C1; have := VhalfLB_pos hd; have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
lemma C2_pos {d : ℕ} (hd : 2 ≤ d) : 0 < C2 d := by
  unfold C2; have := C1_pos hd; have := cA_pos hd; positivity
lemma Ctail_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Ctail d := by
  unfold Ctail; have := C1_pos hd; have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
lemma Clip_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Clip d := by
  unfold Clip; have := C1_pos hd; have := Ctail_pos hd; positivity
lemma Cup_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Cup d := by
  unfold Cup; have := Clip_pos hd; have := C1_pos hd; have := Ctail_pos hd; positivity
lemma eps0_pos {d : ℕ} (hd : 2 ≤ d) : 0 < eps0 d := by
  unfold eps0
  have := cA_pos hd
  have := C1_pos hd
  have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
lemma eps0_le_quarter (d : ℕ) : eps0 d ≤ 1 / 4 := min_le_left _ _
lemma Cdn_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Cdn d := by
  unfold Cdn; have := C1_pos hd; have := eps0_pos hd; have := Clip_pos hd; positivity
lemma Cosc_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Cosc d := by
  unfold Cosc; have := Cup_pos hd; have := Cdn_pos hd; positivity

def kstar (d : ℕ) (r : ℝ) : ℝ :=
  if r ≤ 1 then 1 else (r ^ d)⁻¹

lemma kstar_nonneg {d : ℕ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ kstar d r := by
  unfold kstar; split_ifs <;> positivity

lemma kstar_le_one {d : ℕ} {r : ℝ} : kstar d r ≤ 1 := by
  unfold kstar
  split_ifs with h
  · exact le_rfl
  · have hgt : 1 < r := not_le.mp h
    have h1 : (1 : ℝ) ≤ r ^ d := one_le_pow₀ hgt.le
    exact inv_le_one_of_one_le₀ h1

lemma kstar_eq_inv_pow {d : ℕ} {r : ℝ} (hr : 1 ≤ r) : kstar d r = (r ^ d)⁻¹ := by
  unfold kstar
  split_ifs with h
  · have : r = 1 := le_antisymm h hr
    simp [this]
  · rfl

lemma kstar_le_inv_pow {d : ℕ} {r : ℝ} (hr : 0 < r) : kstar d r ≤ (r ^ d)⁻¹ := by
  unfold kstar
  split_ifs with h
  · exact one_le_inv₀ (pow_pos hr d) |>.mpr (pow_le_one₀ hr.le h)
  · exact le_rfl

lemma measurable_kstar (d : ℕ) : Measurable (kstar d) := by
  unfold kstar
  exact Measurable.ite measurableSet_Iic measurable_const ((measurable_id.pow_const d).inv)

lemma kstar_anti {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    kstar d b ≤ kstar d a := by
  unfold kstar
  split_ifs with hb ha1 ha1
  · exact le_rfl
  · linarith
  · have hbgt : 1 < b := not_le.mp hb
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hbgt.le)
  · have hagt : 1 < a := not_le.mp ha1
    exact inv_anti₀ (pow_pos (by linarith) d) (pow_le_pow_left₀ ha hab d)

lemma abs_kstar_sub_le {d : ℕ} (hd : 2 ≤ d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |kstar d u - kstar d v| ≤ (d : ℝ) * |u - v| * ((max 1 (min u v)) ^ (d + 1))⁻¹ := by
  suffices hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      kstar d a - kstar d b ≤ (d : ℝ) * (b - a) * ((max 1 a) ^ (d + 1))⁻¹ by
    rcases le_total u v with huv | hvu
    · have h1 := hmono u v hu huv
      have hge := kstar_anti (d := d) hu huv
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (sub_nonpos.mpr huv),
        neg_sub, min_eq_left huv]
      exact h1
    · have h1 := hmono v u hv hvu
      have hge := kstar_anti (d := d) hv hvu
      rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub, abs_of_nonneg (sub_nonneg.mpr hvu),
        min_eq_right hvu]
      exact h1
  intro a b ha hab
  rcases le_or_gt b 1 with hb1 | hb1
  · have ha1 : a ≤ 1 := hab.trans hb1
    simp only [kstar, ha1, hb1, ite_true, sub_self]
    positivity
  · set a' := max 1 a
    have ha'_ge1 : 1 ≤ a' := le_max_left 1 a
    have ha'_pos : 0 < a' := by linarith
    have ha'_le_b : a' ≤ b := max_le hb1.le hab
    have hka : kstar d a = (a' ^ d)⁻¹ := by
      rcases le_or_gt a 1 with ha1 | ha1
      · have : a' = 1 := max_eq_left ha1
        simp [kstar, ha1, this]
      · have : a' = a := max_eq_right ha1.le
        rw [this, kstar_eq_inv_pow ha1.le]
    have hkb : kstar d b = (b ^ d)⁻¹ := kstar_eq_inv_pow hb1.le
    rw [hka, hkb]
    rcases eq_or_lt_of_le ha'_le_b with heq | hlt
    · rw [heq, sub_self]; positivity
    have hderiv : ∀ t ∈ Ico a' b,
        HasDerivAt (fun s : ℝ => (s ^ d)⁻¹) (-(d : ℝ) * (t ^ (d + 1))⁻¹) t := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ha'_pos ht.1
      have hpow : HasDerivAt (fun s : ℝ => s ^ d) ((d : ℝ) * t ^ (d - 1)) t := by
        simpa using hasDerivAt_pow d t
      have hinv := hpow.inv (pow_ne_zero d htpos.ne')
      convert hinv using 1
      have hne : t ≠ 0 := htpos.ne'
      have hexp : t ^ (d + 1) = t ^ (d - 1) * t ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have h2d : (t ^ d) ^ 2 = t ^ (d - 1) * t ^ (d + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [h2d]
      have ht1 : t ^ (d - 1) ≠ 0 := pow_ne_zero _ hne
      have ht2 : t ^ (d + 1) ≠ 0 := pow_ne_zero _ hne
      field_simp
    have hcont : ContinuousOn (fun s : ℝ => (s ^ d)⁻¹) (Icc a' b) :=
      ContinuousOn.inv₀ (continuous_pow d).continuousOn
        (fun t ht => pow_ne_zero d (lt_of_lt_of_le ha'_pos ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => (s ^ d)⁻¹)
      (fun t => -(d : ℝ) * (t ^ (d + 1))⁻¹) hlt hcont (fun t ht => hderiv t ⟨ht.1.le, ht.2⟩)
    have hba : 0 < b - a' := sub_pos.mpr hlt
    have hdiff : (a' ^ d)⁻¹ - (b ^ d)⁻¹ = (d : ℝ) * (c ^ (d + 1))⁻¹ * (b - a') := by
      rw [eq_div_iff hba.ne'] at hslope
      linarith
    have hc_ge : a' ≤ c := hc.1.le
    have hinv_le : (c ^ (d + 1))⁻¹ ≤ (a' ^ (d + 1))⁻¹ :=
      inv_anti₀ (pow_pos ha'_pos (d + 1)) (pow_le_pow_left₀ ha'_pos.le hc_ge (d + 1))
    have hba_le : b - a' ≤ b - a := by linarith [le_max_right 1 a]
    calc
      (a' ^ d)⁻¹ - (b ^ d)⁻¹ = (d : ℝ) * (c ^ (d + 1))⁻¹ * (b - a') := hdiff
      _ ≤ (d : ℝ) * (a' ^ (d + 1))⁻¹ * (b - a) := by
        have h1 : (d : ℝ) * (c ^ (d + 1))⁻¹ ≤ (d : ℝ) * (a' ^ (d + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg d)
        exact mul_le_mul h1 hba_le hba.le (by positivity)
      _ = (d : ℝ) * (b - a) * (a' ^ (d + 1))⁻¹ := by ring

/-! ### Rescaled Configuration Structure and Parts 2–3 Bounds -/

structure RescaledCfg (d N : ℕ) where
  hd : 2 ≤ d
  hN : 2 ≤ N
  x : Fin N → S d
  R : ℝ
  hR_half : (1 / 2 : ℝ) ≤ R
  hsep : ∀ i j : Fin N, i ≠ j → 1 ≤ R * dist (x i).1 (x j).1
  hclose : ∃ i j : Fin N, i ≠ j ∧ R * dist (x i).1 (x j).1 = 1
  hmin : ∀ (i : Fin N) (w : S d), (∀ j : Fin N, j ≠ i → w ≠ x j) →
    ∑ j ∈ Finset.univ.erase i, ((R * dist (x i).1 (x j).1) ^ d)⁻¹ ≤
      ∑ j ∈ Finset.univ.erase i, ((R * dist w.1 (x j).1) ^ d)⁻¹

namespace RescaledCfg

variable {d N : ℕ} (cfg : RescaledCfg d N)

lemma hR_pos : 0 < cfg.R := by linarith [cfg.hR_half]
lemma h2R_ge1 : (1 : ℝ) ≤ 2 * cfg.R := by linarith [cfg.hR_half]

def dR (w z : S d) : ℝ := cfg.R * dist w.1 z.1

lemma dR_nonneg (w z : S d) : 0 ≤ cfg.dR w z :=
  mul_nonneg cfg.hR_pos.le dist_nonneg

lemma dR_le_two_R (w z : S d) : cfg.dR w z ≤ 2 * cfg.R := by
  unfold dR
  have h := sphere_dist_le_two w z
  nlinarith [cfg.hR_pos]

lemma dR_symm (w z : S d) : cfg.dR w z = cfg.dR z w := by
  simp [dR, dist_comm]

lemma dR_self (w : S d) : cfg.dR w w = 0 := by
  simp [dR]

lemma dR_triangle (u v w : S d) : cfg.dR u w ≤ cfg.dR u v + cfg.dR v w := by
  unfold dR
  have := dist_triangle u.1 v.1 w.1
  nlinarith [cfg.hR_pos]

lemma dR_pos_of_ne {w z : S d} (h : w ≠ z) : 0 < cfg.dR w z :=
  mul_pos cfg.hR_pos (dist_pos.mpr (fun h1 => h (Subtype.ext h1)))

lemma x_inj : Function.Injective cfg.x := by
  intro i j hij
  by_contra hne
  have h1 := cfg.hsep i j hne
  rw [hij, dist_self, mul_zero] at h1
  linarith

def V (t : ℝ) : ℝ := Vvol d cfg.R t
def rhoR : ℝ := (N : ℝ) / cfg.V (2 * cfg.R)

def cntClosed (z : S d) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t)).card : ℝ)

def cntOpen (z : S d) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) < t)).card : ℝ)

def m (z : S d) (t : ℝ) : ℝ := cfg.cntClosed z t / cfg.V t

lemma V_half_ge : VhalfLB d ≤ cfg.V (1 / 2) := by
  unfold V VhalfLB
  exact cA_mul_pow_le_Vvol cfg.hd cfg.hR_pos (by norm_num) (by linarith [cfg.hR_half])

lemma V_two_R_pos : 0 < cfg.V (2 * cfg.R) :=
  Vvol_pos cfg.hd cfg.hR_pos (by linarith [cfg.hR_pos]) le_rfl

/-- Fundamental packing bound for any shell `[a, b]` around any center `z`. -/
lemma shell_card_le_V (z : S d) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    ((Finset.univ.filter (fun i : Fin N => a ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ b)).card : ℝ) *
        cfg.V (1 / 2) ≤
      cfg.V (min (2 * cfg.R) (b + 1 / 2)) - cfg.V (min (2 * cfg.R) (max 0 (a - 1 / 2))) := by
  set S_idx := Finset.univ.filter (fun i : Fin N => a ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ b)
  set a' := min (2 * cfg.R) (max 0 (a - 1 / 2))
  set b' := min (2 * cfg.R) (b + 1 / 2)
  have ha'0 : 0 ≤ a' := le_min (by linarith [cfg.hR_pos]) (le_max_left _ _)
  have hab' : a' ≤ b' := min_le_min_left _ (max_le (by linarith) (by linarith))
  have hb'2 : b' ≤ 2 * cfg.R := min_le_left _ _
  let B : Fin N → Set (S d) := fun i => {w : S d | cfg.dR w (cfg.x i) < 1 / 2}
  let Ann : Set (S d) := {w : S d | a' ≤ cfg.dR w z ∧ cfg.dR w z ≤ b'}
  have hB_meas : ∀ i : Fin N, MeasurableSet (B i) := fun i =>
    measurableSet_lt (measurable_const.mul
      (continuous_subtype_val.dist continuous_const).measurable) measurable_const
  have hB_disj : Set.PairwiseDisjoint (↑S_idx : Set (Fin N)) B := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    have h1 := cfg.hsep i j hij
    have htri : cfg.dR (cfg.x i) (cfg.x j) ≤ cfg.dR (cfg.x i) w + cfg.dR w (cfg.x j) :=
      cfg.dR_triangle _ _ _
    rw [cfg.dR_symm (cfg.x i) w] at htri
    change cfg.dR w (cfg.x i) < 1 / 2 at hwi
    change cfg.dR w (cfg.x j) < 1 / 2 at hwj
    change 1 ≤ cfg.dR (cfg.x i) (cfg.x j) at h1
    linarith
  have hB_sub : (⋃ i ∈ S_idx, B i) ⊆ Ann := by
    intro w hw
    simp only [mem_iUnion] at hw
    rcases hw with ⟨i, hi, hwi⟩
    have hi' := (Finset.mem_filter.mp hi).2
    change cfg.dR w (cfg.x i) < 1 / 2 at hwi
    have htri1 := cfg.dR_triangle w (cfg.x i) z
    have htri2 := cfg.dR_triangle (cfg.x i) w z
    rw [cfg.dR_symm (cfg.x i) z] at htri1 htri2
    rw [cfg.dR_symm (cfg.x i) w] at htri2
    constructor
    · exact le_trans (min_le_right _ _) (max_le (cfg.dR_nonneg w z) (by linarith))
    · exact le_min (cfg.dR_le_two_R w z) (by linarith)
  have hmeas_union : sigma d (⋃ i ∈ S_idx, B i) = ∑ i ∈ S_idx, sigma d (B i) :=
    measure_biUnion_finset hB_disj fun i _ => hB_meas i
  have hB_val : ∀ i : Fin N, sigma d (B i) = ENNReal.ofReal (cfg.V (1 / 2) / cfg.V (2 * cfg.R)) :=
    fun i => sigma_rescaled_openCap cfg.hd cfg.hR_pos (cfg.x i) (by norm_num) (by linarith [cfg.hR_half])
  have hAnn_val : sigma d Ann = ENNReal.ofReal ((cfg.V b' - cfg.V a') / cfg.V (2 * cfg.R)) :=
    sigma_rescaled_annulus cfg.hd cfg.hR_pos z ha'0 hab' hb'2
  have hle_enn : ENNReal.ofReal ((S_idx.card : ℝ) * (cfg.V (1 / 2) / cfg.V (2 * cfg.R))) ≤
      ENNReal.ofReal ((cfg.V b' - cfg.V a') / cfg.V (2 * cfg.R)) := by
    calc
      ENNReal.ofReal ((S_idx.card : ℝ) * (cfg.V (1 / 2) / cfg.V (2 * cfg.R)))
          = (S_idx.card : ℝ≥0∞) * ENNReal.ofReal (cfg.V (1 / 2) / cfg.V (2 * cfg.R)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ i ∈ S_idx, sigma d (B i) := by
            rw [Finset.sum_congr rfl fun i _ => hB_val i, Finset.sum_const, nsmul_eq_mul]
      _ = sigma d (⋃ i ∈ S_idx, B i) := hmeas_union.symm
      _ ≤ sigma d Ann := measure_mono hB_sub
      _ = ENNReal.ofReal ((cfg.V b' - cfg.V a') / cfg.V (2 * cfg.R)) := hAnn_val
  have hVdiff_nn : 0 ≤ (cfg.V b' - cfg.V a') / cfg.V (2 * cfg.R) :=
    div_nonneg (sub_nonneg.mpr (Vvol_mono cfg.hd cfg.hR_pos ha'0 hab' hb'2)) cfg.V_two_R_pos.le
  have hle_real := (ENNReal.ofReal_le_ofReal_iff hVdiff_nn).mp hle_enn
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right cfg.V_two_R_pos] at hle_real
  exact hle_real

lemma shell_card_le (z : S d) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    ((Finset.univ.filter (fun i : Fin N => a ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ b)).card : ℝ) ≤
      Csh d * (b - a + 1) * (b + 1) ^ (d - 1) := by
  have hV := cfg.shell_card_le_V z ha0 hab
  set a' := min (2 * cfg.R) (max 0 (a - 1 / 2))
  set b' := min (2 * cfg.R) (b + 1 / 2)
  have ha'0 : 0 ≤ a' := le_min (by linarith [cfg.hR_pos]) (le_max_left _ _)
  have hab' : a' ≤ b' := min_le_min_left _ (max_le (by linarith) (by linarith))
  have hb'2 : b' ≤ 2 * cfg.R := min_le_left _ _
  have hVsub : cfg.V b' - cfg.V a' ≤ (b' - a') * b' ^ (d - 1) :=
    Vvol_sub_le cfg.hd cfg.hR_pos ha'0 hab' hb'2
  have hba'_le : b' - a' ≤ b - a + 1 := by
    rcases le_or_gt (2 * cfg.R) (a - 1 / 2) with h2a | h2a
    · have ha'eq : a' = 2 * cfg.R := min_eq_left (h2a.trans (le_max_right _ _))
      have hb'eq : b' = 2 * cfg.R := min_eq_left (by linarith)
      rw [ha'eq, hb'eq, sub_self]
      linarith
    · have ha'eq : a' = max 0 (a - 1 / 2) := min_eq_right (max_le (by linarith [cfg.hR_pos]) h2a.le)
      have hb'le : b' ≤ b + 1 / 2 := min_le_right _ _
      rw [ha'eq]
      rcases le_or_gt a (1 / 2) with ha12 | ha12
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
  have hb'_le : b' ≤ b + 1 := (min_le_right _ _).trans (by linarith)
  have hb'_nn : 0 ≤ b' := ha'0.trans hab'
  have hVhalf_pos : 0 < VhalfLB d := VhalfLB_pos cfg.hd
  have hVhalf_le : VhalfLB d ≤ cfg.V (1 / 2) := cfg.V_half_ge
  have hprod : ((Finset.univ.filter (fun i : Fin N =>
      a ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ b)).card : ℝ) * VhalfLB d ≤
      (b - a + 1) * (b + 1) ^ (d - 1) := by
    calc
      _ ≤ ((Finset.univ.filter (fun i : Fin N =>
          a ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ b)).card : ℝ) * cfg.V (1 / 2) :=
            mul_le_mul_of_nonneg_left hVhalf_le (Nat.cast_nonneg _)
      _ ≤ cfg.V b' - cfg.V a' := hV
      _ ≤ (b' - a') * b' ^ (d - 1) := hVsub
      _ ≤ (b - a + 1) * (b + 1) ^ (d - 1) :=
            mul_le_mul hba'_le (pow_le_pow_left₀ hb'_nn hb'_le _) (pow_nonneg hb'_nn _) (by linarith)
  unfold Csh
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hVhalf_pos]
  exact hprod

lemma rhoR_le : cfg.rhoR ≤ C0 d := by
  have h0 : Finset.univ.filter (fun i : Fin N =>
      (0 : ℝ) ≤ cfg.dR (e0 d) (cfg.x i) ∧ cfg.dR (e0 d) (cfg.x i) ≤ 2 * cfg.R) = Finset.univ := by
    ext i; simp [cfg.dR_nonneg, cfg.dR_le_two_R]
  have hV := cfg.shell_card_le_V (e0 d) (a := 0) (b := 2 * cfg.R) le_rfl (by linarith [cfg.hR_pos])
  rw [h0, Finset.card_univ, Fintype.card_fin] at hV
  have hmin1 : min (2 * cfg.R) (2 * cfg.R + 1 / 2) = 2 * cfg.R := min_eq_left (by linarith)
  have hmin0 : min (2 * cfg.R) (max 0 (0 - 1 / 2)) = 0 := by
    rw [show max (0 : ℝ) (0 - 1 / 2) = 0 from max_eq_left (by norm_num)]
    exact min_eq_right (by linarith [cfg.hR_pos])
  have hV0 : cfg.V 0 = 0 := by simp [V, Vvol, Afunc]
  rw [hmin1, hmin0, hV0, sub_zero] at hV
  have hVhalf_pos : 0 < VhalfLB d := VhalfLB_pos cfg.hd
  have hNle : (N : ℝ) * VhalfLB d ≤ cfg.V (2 * cfg.R) :=
    (mul_le_mul_of_nonneg_left cfg.V_half_ge (Nat.cast_nonneg N)).trans hV
  unfold rhoR C0
  rw [div_le_iff₀ cfg.V_two_R_pos, inv_mul_eq_div, le_div_iff₀ hVhalf_pos]
  linarith

lemma cntClosed_le (z : S d) {t : ℝ} (ht0 : 0 ≤ t) :
    cfg.cntClosed z t ≤ C1 d * (t + 1) ^ d := by
  have hfilt : Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t) =
      Finset.univ.filter (fun i : Fin N => 0 ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ t) := by
    ext i; simp [cfg.dR_nonneg]
  have hV := cfg.shell_card_le_V z (a := 0) (b := t) le_rfl ht0
  rw [← hfilt] at hV
  have hmin0 : min (2 * cfg.R) (max 0 (0 - 1 / 2)) = 0 := by
    rw [show max (0 : ℝ) (0 - 1 / 2) = 0 from max_eq_left (by norm_num)]
    exact min_eq_right (by linarith [cfg.hR_pos])
  have hV0 : cfg.V 0 = 0 := by simp [V, Vvol, Afunc]
  rw [hmin0, hV0, sub_zero] at hV
  have hVb : cfg.V (min (2 * cfg.R) (t + 1 / 2)) ≤ (t + 1) ^ d / (d : ℝ) := by
    have hle : cfg.V (min (2 * cfg.R) (t + 1 / 2)) ≤ (min (2 * cfg.R) (t + 1 / 2)) ^ d / (d : ℝ) :=
      Vvol_le_pow_div cfg.hd cfg.hR_pos
        (le_min (by linarith [cfg.hR_pos]) (by linarith)) (min_le_left _ _)
    have hpow : (min (2 * cfg.R) (t + 1 / 2)) ^ d ≤ (t + 1) ^ d :=
      pow_le_pow_left₀ (le_min (by linarith [cfg.hR_pos]) (by linarith))
        ((min_le_right _ _).trans (by linarith)) d
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
    exact hle.trans (div_le_div_of_nonneg_right hpow hdpos.le)
  have hVhalf_pos : 0 < VhalfLB d := VhalfLB_pos cfg.hd
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
  have hprod : cfg.cntClosed z t * ((d : ℝ) * VhalfLB d) ≤ (t + 1) ^ d := by
    have h1 : cfg.cntClosed z t * VhalfLB d ≤ (t + 1) ^ d / (d : ℝ) := by
      unfold cntClosed
      exact (mul_le_mul_of_nonneg_left cfg.V_half_ge (Nat.cast_nonneg _)).trans (hV.trans hVb)
    have := (le_div_iff₀ hdpos).mp h1
    linarith
  unfold C1
  rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hdpos hVhalf_pos)]
  exact hprod

lemma m_le (z : S d) {t : ℝ} (ht : 1 / 2 ≤ t) (ht2 : t ≤ 2 * cfg.R) :
    cfg.m z t ≤ C2 d := by
  have ht0 : 0 < t := by linarith
  have hcnt : cfg.cntClosed z t ≤ C1 d * (3 * t) ^ d := by
    calc
      cfg.cntClosed z t ≤ C1 d * (t + 1) ^ d := cfg.cntClosed_le z ht0.le
      _ ≤ C1 d * (3 * t) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) (C1_pos cfg.hd).le
  have hV : cA d * t ^ d ≤ cfg.V t := cA_mul_pow_le_Vvol cfg.hd cfg.hR_pos ht0.le ht2
  have hVt_pos : 0 < cfg.V t := Vvol_pos cfg.hd cfg.hR_pos ht0 ht2
  unfold m C2
  rw [div_le_iff₀ hVt_pos]
  calc
    cfg.cntClosed z t ≤ C1 d * (3 * t) ^ d := hcnt
    _ = (C1 d * (3 : ℝ) ^ d / cA d) * (cA d * t ^ d) := by
      rw [mul_pow]
      have hne : cA d ≠ 0 := (cA_pos cfg.hd).ne'
      field_simp
    _ ≤ (C1 d * (3 : ℝ) ^ d / cA d) * cfg.V t :=
      mul_le_mul_of_nonneg_left hV (by have := C1_pos cfg.hd; have := cA_pos cfg.hd; positivity)

lemma cntClosed_sub_cntOpen_le (z : S d) {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ cfg.cntClosed z t - cfg.cntOpen z t ∧
      cfg.cntClosed z t - cfg.cntOpen z t ≤ Csh d * (t + 1) ^ (d - 1) := by
  set Scl := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ t)
  set Sop := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) < t)
  set Seq := Finset.univ.filter (fun i : Fin N => t ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) ≤ t)
  have hsub : Sop ⊆ Scl := fun i hi => by
    simp only [Sop, Scl, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.le
  have hsdiff : Scl \ Sop = Seq := by
    ext i
    simp only [Scl, Sop, Seq, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt, and_comm]
  have hcard : cfg.cntClosed z t - cfg.cntOpen z t = (Seq.card : ℝ) := by
    unfold cntClosed cntOpen
    rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hcard]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hsh := cfg.shell_card_le z (a := t) (b := t) ht0 le_rfl
  simpa only [sub_self, zero_add, mul_one] using hsh

/-! ### Part 3: Tail-Difference Lemma, Truncated Potential `Ψ`, and Oscillation Bound -/

lemma tail_diff_bound (z w : S d) {Δ M : ℝ} (hΔ : 0 < Δ) (hM1 : 1 ≤ M) (h2Δ : 2 * Δ ≤ M)
    (hzw : cfg.dR z w ≤ Δ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => M ≤ cfg.dR z (cfg.x i)),
        |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| ≤
      Ctail d * (Δ / M) := by
  have hMpos : 0 < M := by linarith
  -- Choose K large enough that 2^K * M > 2 * R
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * cfg.R < (2 : ℝ) ^ K * M := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * cfg.R / M)
    refine ⟨K, ?_⟩
    have h2K : (K : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast Nat.lt_two_pow_self (n := K)
    have hdiv : 2 * cfg.R / M < (2 : ℝ) ^ K := hK.trans h2K
    exact (div_lt_iff₀ hMpos).mp hdiv
  let S_all := Finset.univ.filter (fun i : Fin N => M ≤ cfg.dR z (cfg.x i))
  let shell : ℕ → Finset (Fin N) := fun k =>
    Finset.univ.filter (fun i : Fin N =>
      (2 : ℝ) ^ k * M ≤ cfg.dR z (cfg.x i) ∧ cfg.dR z (cfg.x i) < (2 : ℝ) ^ (k + 1) * M)
  have hcov : S_all ⊆ (Finset.range K).biUnion shell := by
    intro i hi
    have hiM : M ≤ cfg.dR z (cfg.x i) := (Finset.mem_filter.mp hi).2
    have hiR : cfg.dR z (cfg.x i) < (2 : ℝ) ^ K * M := lt_of_le_of_lt (cfg.dR_le_two_R _ _) hK
    -- Find largest k < K with 2^k * M ≤ dR z (x i)
    have hex : ∃ k < K, (2 : ℝ) ^ k * M ≤ cfg.dR z (cfg.x i) ∧
        cfg.dR z (cfg.x i) < (2 : ℝ) ^ (k + 1) * M := by
      have hne : (Finset.range K |>.filter (fun k => (2 : ℝ) ^ k * M ≤ cfg.dR z (cfg.x i))).Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simpa using hiM⟩⟩
        by_contra hK0
        have hKeq : K = 0 := by omega
        subst hKeq
        simp at hiR
        linarith
      let k := (Finset.range K |>.filter (fun k => (2 : ℝ) ^ k * M ≤ cfg.dR z (cfg.x i))).max' hne
      have hk_mem := Finset.max'_mem _ hne
      have hk_lt : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hk_le : (2 : ℝ) ^ k * M ≤ cfg.dR z (cfg.x i) := (Finset.mem_filter.mp hk_mem).2
      refine ⟨k, hk_lt, hk_le, ?_⟩
      by_contra hge
      have hge' : (2 : ℝ) ^ (k + 1) * M ≤ cfg.dR z (cfg.x i) := not_lt.mp hge
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hsucc | hsucc
      · have hk1 : k + 1 = K := hsucc
        rw [hk1] at hge'; linarith
      · have hmem' : k + 1 ∈ (Finset.range K).filter
            (fun k => (2 : ℝ) ^ k * M ≤ cfg.dR z (cfg.x i)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc, hge'⟩
        have hle := Finset.le_max' _ _ hmem'
        omega
    rcases hex with ⟨k, hkK, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkK,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have hshell_bound : ∀ k : ℕ,
      ∑ i ∈ shell k, |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| ≤
        (d : ℝ) * (2 : ℝ) ^ (d + 1) * C1 d * (3 : ℝ) ^ d * (Δ / M) * ((1 / 2 : ℝ) ^ k) := by
    intro k
    set r := (2 : ℝ) ^ k * M
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hrpos : 0 < r := by linarith
    have hterm : ∀ i ∈ shell k,
        |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| ≤
          (d : ℝ) * (2 : ℝ) ^ (d + 1) * Δ * (r ^ (d + 1))⁻¹ := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hru : r ≤ cfg.dR z (cfg.x i) := hi'.1
      have hdiff : |cfg.dR z (cfg.x i) - cfg.dR w (cfg.x i)| ≤ Δ := by
        rw [abs_le]
        have t1 := cfg.dR_triangle z w (cfg.x i)
        have t2 := cfg.dR_triangle w z (cfg.x i)
        rw [cfg.dR_symm w z] at t2
        constructor <;> linarith
      have hv_ge : r / 2 ≤ cfg.dR w (cfg.x i) := by
        have h2Δr : 2 * Δ ≤ r := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        have t2 := cfg.dR_triangle z w (cfg.x i)
        linarith
      have hmin_ge : r / 2 ≤ max 1 (min (cfg.dR z (cfg.x i)) (cfg.dR w (cfg.x i))) :=
        le_trans (le_min (by linarith) hv_ge) (le_max_right 1 _)
      have hbase := abs_kstar_sub_le cfg.hd (cfg.dR_nonneg z (cfg.x i)) (cfg.dR_nonneg w (cfg.x i))
      have hinv : ((max 1 (min (cfg.dR z (cfg.x i)) (cfg.dR w (cfg.x i)))) ^ (d + 1))⁻¹ ≤
          ((r / 2) ^ (d + 1))⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) (d + 1))
          (pow_le_pow_left₀ (by linarith) hmin_ge (d + 1))
      have hinv2 : ((r / 2) ^ (d + 1))⁻¹ = (2 : ℝ) ^ (d + 1) * (r ^ (d + 1))⁻¹ := by
        rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
      calc
        |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))|
            ≤ (d : ℝ) * |cfg.dR z (cfg.x i) - cfg.dR w (cfg.x i)| *
              ((max 1 (min (cfg.dR z (cfg.x i)) (cfg.dR w (cfg.x i)))) ^ (d + 1))⁻¹ := hbase
        _ ≤ (d : ℝ) * Δ * ((r / 2) ^ (d + 1))⁻¹ := by
            have h1 : (d : ℝ) * |cfg.dR z (cfg.x i) - cfg.dR w (cfg.x i)| ≤ (d : ℝ) * Δ :=
              mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg d)
            exact mul_le_mul h1 hinv (by positivity) (by positivity)
        _ = (d : ℝ) * (2 : ℝ) ^ (d + 1) * Δ * (r ^ (d + 1))⁻¹ := by
            rw [hinv2]; ring
    have hcard : ((shell k).card : ℝ) ≤ C1 d * (3 * r) ^ d := by
      have hsub : shell k ⊆ Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 2 * r) := by
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have : (2 : ℝ) ^ (k + 1) * M = 2 * r := by dsimp only [r]; rw [pow_succ]; ring
        linarith
      have hle1 : ((shell k).card : ℝ) ≤ cfg.cntClosed z (2 * r) := by
        unfold cntClosed
        exact_mod_cast Finset.card_le_card hsub
      have hle2 := cfg.cntClosed_le z (t := 2 * r) (by linarith)
      have h3r : 2 * r + 1 ≤ 3 * r := by linarith
      calc
        ((shell k).card : ℝ) ≤ C1 d * (2 * r + 1) ^ d := hle1.trans hle2
        _ ≤ C1 d * (3 * r) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h3r d) (C1_pos cfg.hd).le
    calc
      ∑ i ∈ shell k, |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))|
          ≤ ∑ _i ∈ shell k, ((d : ℝ) * (2 : ℝ) ^ (d + 1) * Δ * (r ^ (d + 1))⁻¹) :=
            Finset.sum_le_sum hterm
      _ = ((shell k).card : ℝ) * ((d : ℝ) * (2 : ℝ) ^ (d + 1) * Δ * (r ^ (d + 1))⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C1 d * (3 * r) ^ d) * ((d : ℝ) * (2 : ℝ) ^ (d + 1) * Δ * (r ^ (d + 1))⁻¹) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (d : ℝ) * (2 : ℝ) ^ (d + 1) * C1 d * (3 : ℝ) ^ d * (Δ / M) * ((1 / 2 : ℝ) ^ k) := by
            rw [mul_pow, pow_succ r d]
            have hrn : r ≠ 0 := hrpos.ne'
            have hrdn : r ^ d ≠ 0 := pow_ne_zero d hrn
            have h2kn : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hMn : M ≠ 0 := hMpos.ne'
            dsimp only [r] at hrn hrdn ⊢
            rw [one_div_pow]
            field_simp
  have hgeom : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    have heq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
    linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) shell := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k1 + 1) ≤ (2 : ℝ) ^ k2 :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have : (2 : ℝ) ^ (k1 + 1) * M ≤ (2 : ℝ) ^ k2 * M :=
        mul_le_mul_of_nonneg_right hpow hMpos.le
      linarith
    · have hpow : (2 : ℝ) ^ (k2 + 1) ≤ (2 : ℝ) ^ k1 :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      have : (2 : ℝ) ^ (k2 + 1) * M ≤ (2 : ℝ) ^ k1 * M :=
        mul_le_mul_of_nonneg_right hpow hMpos.le
      linarith
  calc
    ∑ i ∈ S_all, |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))|
        ≤ ∑ i ∈ (Finset.range K).biUnion shell,
            |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => abs_nonneg _)
    _ = ∑ k ∈ Finset.range K, ∑ i ∈ shell k,
          |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| :=
          Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range K,
          ((d : ℝ) * (2 : ℝ) ^ (d + 1) * C1 d * (3 : ℝ) ^ d * (Δ / M) * ((1 / 2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ => hshell_bound k
    _ = ((d : ℝ) * (2 : ℝ) ^ (d + 1) * C1 d * (3 : ℝ) ^ d * (Δ / M)) *
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]
    _ ≤ ((d : ℝ) * (2 : ℝ) ^ (d + 1) * C1 d * (3 : ℝ) ^ d * (Δ / M)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by have := C1_pos cfg.hd; positivity)
    _ = Ctail d * (Δ / M) := by
          unfold Ctail
          rw [pow_succ (2 : ℝ) (d + 1)]
          ring

def Psi (z : S d) : ℝ := ∑ i : Fin N, kstar d (cfg.dR z (cfg.x i))

def U (i : Fin N) (w : S d) : ℝ := ∑ j ∈ Finset.univ.erase i, (cfg.dR w (cfg.x j) ^ d)⁻¹

lemma univ_nonempty (cfg : RescaledCfg d N) : (Finset.univ : Finset (Fin N)).Nonempty :=
  ⟨⟨0, by have := cfg.hN; omega⟩, Finset.mem_univ _⟩

def aMax : ℝ :=
  (Finset.univ.image (fun i : Fin N => cfg.U i (cfg.x i))).max'
    (Finset.Nonempty.image cfg.univ_nonempty _)

lemma U_le_aMax (i : Fin N) : cfg.U i (cfg.x i) ≤ cfg.aMax := by
  unfold aMax
  exact Finset.le_max' (Finset.univ.image (fun i : Fin N => cfg.U i (cfg.x i)))
    (cfg.U i (cfg.x i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma exists_aMax : ∃ i : Fin N, cfg.U i (cfg.x i) = cfg.aMax := by
  have hmem := Finset.max'_mem
    (Finset.univ.image (fun i : Fin N => cfg.U i (cfg.x i)))
    (Finset.Nonempty.image cfg.univ_nonempty _)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

lemma Psi_at_particle (i : Fin N) : cfg.Psi (cfg.x i) = 1 + cfg.U i (cfg.x i) := by
  unfold Psi U
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0 : kstar d (cfg.dR (cfg.x i) (cfg.x i)) = 1 := by
    rw [cfg.dR_self]; simp [kstar]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact kstar_eq_inv_pow (cfg.hsep i j hne)

lemma Psi_unit_lip {z w : S d} (hzw : cfg.dR z w ≤ 1) :
    |cfg.Psi z - cfg.Psi w| ≤ Clip d := by
  unfold Psi
  rw [← Finset.sum_sub_distrib]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin N => (2 : ℝ) ≤ cfg.dR z (cfg.x i))
    (fun i => |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))|)
  have htail := cfg.tail_diff_bound z w (Δ := 1) (M := 2) (by norm_num) (by norm_num) (by norm_num) hzw
  have hnear : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (2 : ℝ) ≤ cfg.dR z (cfg.x i)),
      |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| ≤ C1 d * (3 : ℝ) ^ d := by
    have h1 : ∀ i : Fin N, |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| ≤ 1 := by
      intro i
      rw [abs_le]
      have hz0 := kstar_nonneg (d := d) (cfg.dR_nonneg z (cfg.x i))
      have hz1 := kstar_le_one (d := d) (r := cfg.dR z (cfg.x i))
      have hw0 := kstar_nonneg (d := d) (cfg.dR_nonneg w (cfg.x i))
      have hw1 := kstar_le_one (d := d) (r := cfg.dR w (cfg.x i))
      constructor <;> linarith
    have hsub : Finset.univ.filter (fun i : Fin N => ¬ (2 : ℝ) ≤ cfg.dR z (cfg.x i)) ⊆
        Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 2) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi ⊢
      exact hi.le
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (2 : ℝ) ≤ cfg.dR z (cfg.x i)),
          |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))|
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin N => ¬ (2 : ℝ) ≤ cfg.dR z (cfg.x i)), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => h1 i
      _ = ((Finset.univ.filter (fun i : Fin N => ¬ (2 : ℝ) ≤ cfg.dR z (cfg.x i))).card : ℝ) := by
            simp
      _ ≤ cfg.cntClosed z 2 := by
            unfold cntClosed
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ C1 d * (2 + 1) ^ d := cfg.cntClosed_le z (by norm_num)
      _ = C1 d * (3 : ℝ) ^ d := by norm_num
  calc
    |∑ i : Fin N, (kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i)))|
        ≤ ∑ i : Fin N, |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR w (cfg.x i))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ Finset.univ.filter (fun i : Fin N => (2 : ℝ) ≤ cfg.dR z (cfg.x i)), _) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (2 : ℝ) ≤ cfg.dR z (cfg.x i)), _) :=
          hsplit.symm
    _ ≤ Ctail d * (1 / 2) + C1 d * (3 : ℝ) ^ d := add_le_add htail hnear
    _ = Clip d := by unfold Clip; ring

lemma Psi_le_aMax_add (z : S d) : cfg.Psi z ≤ cfg.aMax + Cup d := by
  -- Pick nearest particle j to z
  obtain ⟨j, _, hj_min⟩ := Finset.exists_min_image Finset.univ (fun i => cfg.dR z (cfg.x i))
    cfg.univ_nonempty
  set D := cfg.dR z (cfg.x j)
  have hPsij : cfg.Psi (cfg.x j) ≤ cfg.aMax + 1 := by
    rw [cfg.Psi_at_particle j]
    linarith [cfg.U_le_aMax j]
  rcases le_or_gt D 1 with hD1 | hD1
  · have hlip := (abs_le.mp (cfg.Psi_unit_lip hD1)).2
    have h1 : 0 ≤ C1 d * (3 : ℝ) ^ d + Ctail d / 2 := by
      have := C1_pos cfg.hd; have := Ctail_pos cfg.hd; positivity
    unfold Cup
    linarith
  · have hDpos : 0 < D := by linarith
    have h2D1 : 1 ≤ 2 * D := by linarith
    have htail := cfg.tail_diff_bound z (cfg.x j) (Δ := D) (M := 2 * D) hDpos h2D1 le_rfl le_rfl
    have hnear : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (2 * D) ≤ cfg.dR z (cfg.x i)),
        (kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR (cfg.x j) (cfg.x i))) ≤
          C1 d * (3 : ℝ) ^ d := by
      have hterm : ∀ i : Fin N,
          kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR (cfg.x j) (cfg.x i)) ≤ (D ^ d)⁻¹ := by
        intro i
        have hDi : D ≤ cfg.dR z (cfg.x i) := hj_min i (Finset.mem_univ i)
        have hki : kstar d (cfg.dR z (cfg.x i)) ≤ (D ^ d)⁻¹ := by
          rw [kstar_eq_inv_pow (by linarith)]
          exact inv_anti₀ (pow_pos hDpos d) (pow_le_pow_left₀ hDpos.le hDi d)
        have hnn := kstar_nonneg (d := d) (cfg.dR_nonneg (cfg.x j) (cfg.x i))
        linarith
      have hsub : Finset.univ.filter (fun i : Fin N => ¬ (2 * D) ≤ cfg.dR z (cfg.x i)) ⊆
          Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 2 * D) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi ⊢
        exact hi.le
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (2 * D) ≤ cfg.dR z (cfg.x i)),
            (kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR (cfg.x j) (cfg.x i)))
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin N => ¬ (2 * D) ≤ cfg.dR z (cfg.x i)), (D ^ d)⁻¹ :=
              Finset.sum_le_sum fun i _ => hterm i
        _ = ((Finset.univ.filter (fun i : Fin N => ¬ (2 * D) ≤ cfg.dR z (cfg.x i))).card : ℝ) *
              (D ^ d)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ cfg.cntClosed z (2 * D) * (D ^ d)⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              unfold cntClosed
              exact_mod_cast Finset.card_le_card hsub
        _ ≤ (C1 d * (2 * D + 1) ^ d) * (D ^ d)⁻¹ :=
              mul_le_mul_of_nonneg_right (cfg.cntClosed_le z (by linarith)) (by positivity)
        _ ≤ (C1 d * (3 * D) ^ d) * (D ^ d)⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d)
                (C1_pos cfg.hd).le
        _ = C1 d * (3 : ℝ) ^ d := by
              rw [mul_pow]
              have hDn : D ^ d ≠ 0 := pow_ne_zero d hDpos.ne'
              field_simp
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N => 2 * D ≤ cfg.dR z (cfg.x i))
      (fun i => kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR (cfg.x j) (cfg.x i)))
    have htail_le : ∑ i ∈ Finset.univ.filter (fun i : Fin N => 2 * D ≤ cfg.dR z (cfg.x i)),
        (kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR (cfg.x j) (cfg.x i))) ≤ Ctail d / 2 := by
      calc
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => 2 * D ≤ cfg.dR z (cfg.x i)),
              |kstar d (cfg.dR z (cfg.x i)) - kstar d (cfg.dR (cfg.x j) (cfg.x i))| :=
            Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ Ctail d * (D / (2 * D)) := htail
        _ = Ctail d / 2 := by
            have hDn : D ≠ 0 := hDpos.ne'
            field_simp
    have hdiff : cfg.Psi z - cfg.Psi (cfg.x j) ≤ Ctail d / 2 + C1 d * (3 : ℝ) ^ d := by
      unfold Psi
      rw [← Finset.sum_sub_distrib, ← hsplit]
      exact add_le_add htail_le hnear
    have hclip_nn : 0 ≤ Clip d := (Clip_pos cfg.hd).le
    unfold Cup
    linarith

lemma exists_well_separated_in_unit_ball (z : S d) :
    ∃ w : S d, cfg.dR z w ≤ 1 ∧ ∀ i : Fin N, eps0 d ≤ cfg.dR w (cfg.x i) := by
  set S_near := Finset.univ.filter (fun i : Fin N => cfg.dR z (cfg.x i) ≤ 3 / 2)
  let Bz : Set (S d) := {w : S d | cfg.dR w z ≤ 1}
  let Ubad : Set (S d) := ⋃ i ∈ S_near, {w : S d | cfg.dR w (cfg.x i) < eps0 d}
  have heps_pos : 0 < eps0 d := eps0_pos cfg.hd
  have heps_le : eps0 d ≤ 1 / 4 := eps0_le_quarter d
  have hBz : sigma d Bz = ENNReal.ofReal (cfg.V 1 / cfg.V (2 * cfg.R)) :=
    sigma_rescaled_closedCap cfg.hd cfg.hR_pos z (by norm_num) cfg.h2R_ge1
  have hUbad_le : sigma d Ubad ≤
      ENNReal.ofReal ((S_near.card : ℝ) * (cfg.V (eps0 d) / cfg.V (2 * cfg.R))) := by
    calc
      sigma d Ubad ≤ ∑ i ∈ S_near, sigma d {w : S d | cfg.dR w (cfg.x i) < eps0 d} :=
        measure_biUnion_finset_le S_near _
      _ = ∑ _i ∈ S_near, ENNReal.ofReal (cfg.V (eps0 d) / cfg.V (2 * cfg.R)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact sigma_rescaled_openCap cfg.hd cfg.hR_pos (cfg.x i) heps_pos.le
          (by linarith [cfg.h2R_ge1])
      _ = (S_near.card : ℝ≥0∞) * ENNReal.ofReal (cfg.V (eps0 d) / cfg.V (2 * cfg.R)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S_near.card : ℝ) * (cfg.V (eps0 d) / cfg.V (2 * cfg.R))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hV1_ge : cA d ≤ cfg.V 1 := by
    unfold V
    simpa using cA_mul_pow_le_Vvol cfg.hd cfg.hR_pos (by norm_num : (0 : ℝ) ≤ 1) cfg.h2R_ge1
  have hVe_le : cfg.V (eps0 d) ≤ (eps0 d) ^ d / (d : ℝ) :=
    Vvol_le_pow_div cfg.hd cfg.hR_pos heps_pos.le (by linarith [cfg.h2R_ge1])
  have heps_pow : (eps0 d) ^ d ≤
      cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1)) := by
    have hmin : eps0 d ≤
        (cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1))) ^ ((1 : ℝ) / (d : ℝ)) :=
      min_le_right _ _
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
    have hbase : 0 ≤ cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1)) := by
      have := cA_pos cfg.hd; have := C1_pos cfg.hd; positivity
    calc
      (eps0 d) ^ d ≤ ((cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1))) ^
          ((1 : ℝ) / (d : ℝ))) ^ d :=
        pow_le_pow_left₀ heps_pos.le hmin d
      _ = (cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1))) ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      _ = cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1)) := by
        rw [one_div_mul_cancel hdpos.ne', Real.rpow_one]
  have hcard_le : (S_near.card : ℝ) ≤ C1 d * (5 / 2 : ℝ) ^ d := by
    have h := cfg.cntClosed_le z (t := 3 / 2) (by norm_num)
    simpa only [cntClosed, S_near, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] using h
  have hstrict : (S_near.card : ℝ) * cfg.V (eps0 d) < cfg.V 1 := by
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := cfg.hd; omega)
    have hcA : 0 < cA d := cA_pos cfg.hd
    have hden_pos : 0 < C1 d * (5 / 2 : ℝ) ^ d + 1 := by have := C1_pos cfg.hd; positivity
    have h1 : (S_near.card : ℝ) * cfg.V (eps0 d) ≤
        (C1 d * (5 / 2 : ℝ) ^ d) * (cA d / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1))) := by
      have h2 : cfg.V (eps0 d) ≤ cA d / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1)) := by
        calc
          cfg.V (eps0 d) ≤ (eps0 d) ^ d / (d : ℝ) := hVe_le
          _ ≤ (cA d * (d : ℝ) / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1))) / (d : ℝ) :=
            div_le_div_of_nonneg_right heps_pow hdpos.le
          _ = cA d / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1)) := by
            field_simp
      exact mul_le_mul hcard_le h2 (Vvol_pos cfg.hd cfg.hR_pos heps_pos (by linarith [cfg.h2R_ge1])).le
        (by have := C1_pos cfg.hd; positivity)
    have h2 : (C1 d * (5 / 2 : ℝ) ^ d) * (cA d / (2 * (C1 d * (5 / 2 : ℝ) ^ d + 1))) < cA d / 2 := by
      have hlt : C1 d * (5 / 2 : ℝ) ^ d < C1 d * (5 / 2 : ℝ) ^ d + 1 := by linarith
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hmeas_lt : sigma d Ubad < sigma d Bz := by
    refine lt_of_le_of_lt hUbad_le ?_
    rw [hBz]
    refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (Vvol_pos cfg.hd cfg.hR_pos (by norm_num) cfg.h2R_ge1)
      cfg.V_two_R_pos)).mpr ?_
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right cfg.V_two_R_pos]
    exact hstrict
  have hne : (Bz \ Ubad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (not_le_of_gt hmeas_lt) (measure_mono hemp)
  rcases hne with ⟨w, hwBz, hwNotBad⟩
  refine ⟨w, ?_, ?_⟩
  · rw [cfg.dR_symm]; exact hwBz
  · intro i
    by_cases hi : cfg.dR z (cfg.x i) ≤ 3 / 2
    · have hi_mem : i ∈ S_near := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hnot : ¬ cfg.dR w (cfg.x i) < eps0 d := fun hlt =>
        hwNotBad (Set.mem_biUnion hi_mem hlt)
      exact not_lt.mp hnot
    · have hi' : 3 / 2 < cfg.dR z (cfg.x i) := not_le.mp hi
      have htri := cfg.dR_triangle z w (cfg.x i)
      have hwz : cfg.dR z w ≤ 1 := by rw [cfg.dR_symm]; exact hwBz
      linarith

lemma aMax_le_Psi_add (z : S d) : cfg.aMax ≤ cfg.Psi z + Cdn d := by
  obtain ⟨w, hzw, hw_sep⟩ := cfg.exists_well_separated_in_unit_ball z
  obtain ⟨i_max, hi_max⟩ := cfg.exists_aMax
  have hw_ne : ∀ j : Fin N, j ≠ i_max → w ≠ cfg.x j := by
    intro j _ heq
    have hsep := hw_sep j
    rw [heq, cfg.dR_self] at hsep
    linarith [eps0_pos cfg.hd]
  have hmin := cfg.hmin i_max w hw_ne
  have ha_le : cfg.aMax ≤ ∑ j : Fin N, (cfg.dR w (cfg.x j) ^ d)⁻¹ := by
    rw [← hi_max]
    calc
      cfg.U i_max (cfg.x i_max) ≤ cfg.U i_max w := hmin
      _ ≤ ∑ j : Fin N, (cfg.dR w (cfg.x j) ^ d)⁻¹ := by
        unfold U
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun j _ _ => inv_nonneg.mpr (pow_nonneg (cfg.dR_nonneg w (cfg.x j)) d))
  have hdiff : (∑ j : Fin N, (cfg.dR w (cfg.x j) ^ d)⁻¹) - cfg.Psi w ≤
      C1 d * (2 : ℝ) ^ d * ((eps0 d) ^ d)⁻¹ := by
    unfold Psi
    rw [← Finset.sum_sub_distrib]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin N => cfg.dR w (cfg.x j) ≤ 1)
      (fun j => (cfg.dR w (cfg.x j) ^ d)⁻¹ - kstar d (cfg.dR w (cfg.x j)))
    rw [← hsplit]
    have hfar : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ cfg.dR w (cfg.x j) ≤ 1),
        ((cfg.dR w (cfg.x j) ^ d)⁻¹ - kstar d (cfg.dR w (cfg.x j))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hgt : 1 < cfg.dR w (cfg.x j) := not_le.mp (Finset.mem_filter.mp hj).2
      rw [kstar_eq_inv_pow hgt.le, sub_self]
    rw [hfar, add_zero]
    have hterm : ∀ j : Fin N,
        (cfg.dR w (cfg.x j) ^ d)⁻¹ - kstar d (cfg.dR w (cfg.x j)) ≤ ((eps0 d) ^ d)⁻¹ := by
      intro j
      have h1 : (cfg.dR w (cfg.x j) ^ d)⁻¹ ≤ ((eps0 d) ^ d)⁻¹ :=
        inv_anti₀ (pow_pos (eps0_pos cfg.hd) d) (pow_le_pow_left₀ (eps0_pos cfg.hd).le (hw_sep j) d)
      have hnn := kstar_nonneg (d := d) (cfg.dR_nonneg w (cfg.x j))
      linarith
    have heps_pos : 0 < eps0 d := eps0_pos cfg.hd
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => cfg.dR w (cfg.x j) ≤ 1),
          ((cfg.dR w (cfg.x j) ^ d)⁻¹ - kstar d (cfg.dR w (cfg.x j)))
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => cfg.dR w (cfg.x j) ≤ 1),
              ((eps0 d) ^ d)⁻¹ := Finset.sum_le_sum fun j _ => hterm j
      _ = cfg.cntClosed w 1 * ((eps0 d) ^ d)⁻¹ := by
            unfold cntClosed; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C1 d * (1 + 1) ^ d) * ((eps0 d) ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right (cfg.cntClosed_le w (by norm_num)) (by positivity)
      _ = C1 d * (2 : ℝ) ^ d * ((eps0 d) ^ d)⁻¹ := by norm_num
  have hlip := (abs_le.mp (cfg.Psi_unit_lip hzw)).1
  unfold Cdn
  linarith

lemma Psi_osc (z w : S d) : |cfg.Psi z - cfg.Psi w| ≤ Cosc d := by
  have hz1 := cfg.Psi_le_aMax_add z
  have hz2 := cfg.aMax_le_Psi_add z
  have hw1 := cfg.Psi_le_aMax_add w
  have hw2 := cfg.aMax_le_Psi_add w
  rw [abs_le]
  unfold Cosc
  constructor <;> linarith


end RescaledCfg

end GeoLogCrit

end
