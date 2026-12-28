import Mathlib

theorem auxTri (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  have h := dist_triangle (a + b) a 0
  simp only [dist_eq_norm, Real.norm_eq_abs] at h
  have e1 : a + b - a = b := by ring
  have e2 : a - 0 = a := by ring
  have e3 : a + b - 0 = a + b := by ring
  rw [e1, e2, e3] at h
  linarith

theorem auxPairCont {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Set.Icc 0 r)) :
    ContinuousOn (fun u : ℝ => ∫ v in (0 : ℝ)..r, |f u - f v|)
      (Set.Icc 0 r) := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hf u hu)
    (ε / (r + 1)) (div_pos hε (by linarith))
  refine ⟨δ, hδ, fun u' hu' hdist => ?_⟩
  have hfu : dist (f u') (f u) < ε / (r + 1) := hδ' hu' hdist
  have hint : ∀ x : ℝ, IntervalIntegrable (fun v : ℝ => |f x - f v|)
      MeasureTheory.volume 0 r := by
    intro x
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact (continuousOn_const.sub hf).abs
  have hbound : dist (∫ v in (0 : ℝ)..r, |f u' - f v|)
      (∫ v in (0 : ℝ)..r, |f u - f v|) ≤ r * dist (f u') (f u) := by
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint u') (hint u)]
    calc ‖∫ v in (0 : ℝ)..r, (|f u' - f v| - |f u - f v|)‖
        ≤ dist (f u') (f u) * |r - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro v hv
          rw [Real.norm_eq_abs, dist_eq_norm, Real.norm_eq_abs]
          have h := abs_abs_sub_abs_le_abs_sub (f u' - f v) (f u - f v)
          have e : f u' - f v - (f u - f v) = f u' - f u := by ring
          rw [e] at h
          exact h
      _ = r * dist (f u') (f u) := by
          rw [sub_zero, abs_of_nonneg hr, mul_comm]
  have hlt : r * (ε / (r + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : (0 : ℝ) < r + 1)]
    nlinarith [hε]
  exact lt_of_le_of_lt hbound
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfu.le hr) hlt)

theorem auxModel {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) =
      2 * (n : ℝ) * r ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) r,
      (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) =
        r ^ (n + 1) / ((n : ℝ) + 1) - r * u ^ n +
          (2 * (n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1) := by
    intro u hu
    have hleft : (∫ v in (0 : ℝ)..u, |u ^ n - v ^ n|) =
        ∫ v in (0 : ℝ)..u, (u ^ n - v ^ n) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hu.1] at hv
      exact abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv.1 hv.2 n))
    have hright : (∫ v in u..r, |u ^ n - v ^ n|) =
        ∫ v in u..r, (v ^ n - u ^ n) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hu.2] at hv
      show |u ^ n - v ^ n| = v ^ n - u ^ n
      rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu.1 hv.1 n))]
      ring
    have hint : ∀ a b : ℝ, IntervalIntegrable
        (fun v : ℝ => |u ^ n - v ^ n|) MeasureTheory.volume a b := by
      intro a b
      exact ((continuousOn_const.sub
        (continuous_pow n).continuousOn).abs).intervalIntegrable
    have hsplit : (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
        (∫ v in (0 : ℝ)..u, |u ^ n - v ^ n|) =
        ∫ v in u..r, |u ^ n - v ^ n| :=
      intervalIntegral.integral_interval_sub_left (hint 0 r) (hint 0 u)
    rw [hleft, hright] at hsplit
    have hcomp1 : (∫ v in (0 : ℝ)..u, (u ^ n - v ^ n)) =
        u * u ^ n - u ^ (n + 1) / ((n : ℝ) + 1) := by
      rw [intervalIntegral.integral_sub
        (show IntervalIntegrable (fun v : ℝ => u ^ n)
          MeasureTheory.volume 0 u from
          continuousOn_const.intervalIntegrable)
        (show IntervalIntegrable (fun v : ℝ => v ^ n)
          MeasureTheory.volume 0 u from
          (continuous_pow n).continuousOn.intervalIntegrable),
        intervalIntegral.integral_const, integral_pow]
      simp [smul_eq_mul]
    have hcomp2 : (∫ v in u..r, (v ^ n - u ^ n)) =
        (r ^ (n + 1) - u ^ (n + 1)) / ((n : ℝ) + 1) - (r - u) * u ^ n := by
      rw [intervalIntegral.integral_sub
        (show IntervalIntegrable (fun v : ℝ => v ^ n)
          MeasureTheory.volume u r from
          (continuous_pow n).continuousOn.intervalIntegrable)
        (show IntervalIntegrable (fun v : ℝ => u ^ n)
          MeasureTheory.volume u r from
          continuousOn_const.intervalIntegrable),
        integral_pow, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [hcomp1, hcomp2] at hsplit
    have hsum : (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) =
        (u * u ^ n - u ^ (n + 1) / ((n : ℝ) + 1)) +
          ((r ^ (n + 1) - u ^ (n + 1)) / ((n : ℝ) + 1) -
            (r - u) * u ^ n) := by
      linarith [hsplit]
    rw [hsum, pow_succ' u n]
    field_simp
    ring
  rw [intervalIntegral.integral_congr (fun u hu => hinner u (by
    rwa [Set.uIcc_of_le hr] at hu))]
  have hcong : (∫ u in (0 : ℝ)..r, (r ^ (n + 1) / ((n : ℝ) + 1) -
        r * u ^ n + (2 * (n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1))) =
      ∫ u in (0 : ℝ)..r, ((r ^ (n + 1) / ((n : ℝ) + 1) - r * u ^ n) -
        (-((2 * (n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1)))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    ring
  have hIntA : IntervalIntegrable
      (fun u : ℝ => r ^ (n + 1) / ((n : ℝ) + 1) - r * u ^ n)
      MeasureTheory.volume 0 r :=
    (continuousOn_const.sub (continuousOn_const.mul
      (continuous_pow n).continuousOn)).intervalIntegrable
  have hIntB : IntervalIntegrable
      (fun u : ℝ => (2 * (n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1))
      MeasureTheory.volume 0 r :=
    (continuousOn_const.mul
      (continuous_pow (n + 1)).continuousOn).intervalIntegrable
  rw [hcong, intervalIntegral.integral_sub hIntA
      (show IntervalIntegrable
        (fun u : ℝ => -((2 * (n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1)))
        MeasureTheory.volume 0 r from hIntB.neg),
    intervalIntegral.integral_sub
      (show IntervalIntegrable
        (fun u : ℝ => r ^ (n + 1) / ((n : ℝ) + 1))
        MeasureTheory.volume 0 r from
        continuousOn_const.intervalIntegrable)
      (show IntervalIntegrable (fun u : ℝ => r * u ^ n)
        MeasureTheory.volume 0 r from
        (continuousOn_const.mul
          (continuous_pow n).continuousOn).intervalIntegrable),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [smul_eq_mul, sub_zero, zero_pow (Nat.succ_ne_zero n)]
  have hpow : r ^ (n + 2) = r * r ^ (n + 1) := pow_succ' r (n + 1)
  rw [hpow]
  push_cast
  field_simp
  ring

theorem auxInnerCompute {n : ℕ} {r c η : ℝ} (u : ℝ) :
    (∫ v in (0 : ℝ)..r,
      (c * |u ^ n - v ^ n| - (-(η * c * (u ^ n - (-v ^ n)))))) =
      c * (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
        (-(η * c * (r * u ^ n - (-(r ^ (n + 1) / ((n : ℝ) + 1)))))) := by
  have hInt1 : IntervalIntegrable (fun v : ℝ => c * |u ^ n - v ^ n|)
      MeasureTheory.volume 0 r :=
    (continuousOn_const.mul ((continuousOn_const.sub
      (continuous_pow n).continuousOn).abs)).intervalIntegrable
  have hInt2 : IntervalIntegrable (fun v : ℝ => η * c * (u ^ n - (-v ^ n)))
      MeasureTheory.volume 0 r :=
    (continuousOn_const.mul (continuousOn_const.sub
      (continuous_pow n).continuousOn.neg)).intervalIntegrable
  rw [intervalIntegral.integral_sub hInt1
    (show IntervalIntegrable (fun v : ℝ => -(η * c * (u ^ n - (-v ^ n))))
      MeasureTheory.volume 0 r from hInt2.neg),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
  congr 1
  have hcong : (∫ v in (0 : ℝ)..r, η * c * (u ^ n - (-v ^ n))) =
      ∫ v in (0 : ℝ)..r, (η * c * u ^ n - (-(η * c * v ^ n))) := by
    apply intervalIntegral.integral_congr
    intro v hv
    ring
  rw [hcong, intervalIntegral.integral_sub
    (show IntervalIntegrable (fun v : ℝ => η * c * u ^ n)
      MeasureTheory.volume 0 r from
      continuousOn_const.intervalIntegrable)
    (show IntervalIntegrable (fun v : ℝ => -(η * c * v ^ n))
      MeasureTheory.volume 0 r from
      (continuousOn_const.mul
        (continuous_pow n).continuousOn).neg.intervalIntegrable),
    intervalIntegral.integral_const, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [smul_eq_mul, sub_zero, zero_pow (Nat.succ_ne_zero n)]
  ring
theorem auxInnerComputeL {n : ℕ} {r c η : ℝ} (u : ℝ) :
    (∫ v in (0 : ℝ)..r,
      (c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n)))) =
      c * (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
        η * c * (r * u ^ n - (-(r ^ (n + 1) / ((n : ℝ) + 1)))) := by
  have h := auxInnerCompute (n := n) (r := r) (c := c) (η := -η) u
  have hcong : (∫ v in (0 : ℝ)..r,
        (c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n)))) =
      ∫ v in (0 : ℝ)..r,
        (c * |u ^ n - v ^ n| - (-((-η) * c * (u ^ n - (-v ^ n))))) := by
    apply intervalIntegral.integral_congr
    intro v hv
    ring
  rw [hcong, h]
  ring

theorem auxOuterCompute {n : ℕ} {r c η : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    (∫ u in (0 : ℝ)..r,
      (c * (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
        s * (η * c * (r * u ^ n - (-(r ^ (n + 1) / ((n : ℝ) + 1))))))) =
      c * (2 * (n : ℝ) * r ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) -
        s * (η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1))) := by
  have hInt1 : IntervalIntegrable
      (fun u : ℝ => c * ∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|)
      MeasureTheory.volume 0 r :=
    by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact (auxPairCont hr (continuous_pow n).continuousOn).const_mul c
  have hInt2 : IntervalIntegrable
      (fun u : ℝ => s * (η * c * (r * u ^ n - (-(r ^ (n + 1) / ((n : ℝ) + 1)))))) MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_sub hInt1 hInt2,
    intervalIntegral.integral_const_mul, auxModel hr]
  congr 1
  have hcong : (∫ u in (0 : ℝ)..r,
        s * (η * c * (r * u ^ n - (-(r ^ (n + 1) / ((n : ℝ) + 1)))))) =
      ∫ u in (0 : ℝ)..r,
        ((s * (η * c * r)) * u ^ n -
          (-(s * (η * c * (r ^ (n + 1) / ((n : ℝ) + 1)))))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    ring
  rw [hcong, intervalIntegral.integral_sub
    (show IntervalIntegrable (fun u : ℝ => (s * (η * c * r)) * u ^ n)
      MeasureTheory.volume 0 r from
      (continuousOn_const.mul
        (continuous_pow n).continuousOn).intervalIntegrable)
    (show IntervalIntegrable
      (fun u : ℝ => -(s * (η * c * (r ^ (n + 1) / ((n : ℝ) + 1)))))
      MeasureTheory.volume 0 r from
      continuousOn_const.neg.intervalIntegrable),
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_neg, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero, zero_pow (Nat.succ_ne_zero n)]
  have hpow : r ^ (n + 2) = r * r ^ (n + 1) := pow_succ' r (n + 1)
  rw [hpow]
  push_cast
  field_simp
  ring

theorem auxGini {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hφ : ContinuousOn φ (Set.Icc 0 δ)) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto (fun r : ℝ =>
      (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v|) /
        (2 * r * ∫ u in (0 : ℝ)..r, f u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((n : ℝ) / ((n : ℝ) + 2))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / 8) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 8 := min_le_right _ _
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousWithinAt_iff.mp
    (hφ 0 ⟨le_rfl, hδ.le⟩) (η * c) (mul_pos hη hc)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, ?_⟩
  intro r hr hdist
  have hrpos : 0 < r := hr
  have hrδ : r < δ := lt_of_lt_of_le (by
    have h : dist r 0 = r := by simp [abs_of_pos hrpos]
    rw [h] at hdist
    exact hdist) (min_le_left δ δ₁)
  have hrδ₁ : r < δ₁ := lt_of_lt_of_le (by
    have h : dist r 0 = r := by simp [abs_of_pos hrpos]
    rw [h] at hdist
    exact hdist) (min_le_right δ δ₁)
  have hθ : ∀ u ∈ Set.Icc (0 : ℝ) r, |φ u - c| ≤ η * c := by
    intro u hu
    have huδ : u ∈ Set.Icc (0 : ℝ) δ := ⟨hu.1, le_of_lt (lt_of_le_of_lt hu.2 hrδ)⟩
    have hdistu : dist u 0 < δ₁ := by
      have h : dist u 0 = u := by simp [abs_of_nonneg hu.1]
      rw [h]
      exact lt_of_le_of_lt hu.2 hrδ₁
    have h := hδ₁' huδ hdistu
    rw [hφ0, dist_eq_norm, Real.norm_eq_abs] at h
    exact h.le
  have hφbound : ∀ u ∈ Set.Icc (0 : ℝ) r,
      (1 - η) * c ≤ φ u ∧ φ u ≤ (1 + η) * c := by
    intro u hu
    have h := abs_le.mp (hθ u hu)
    constructor <;> linarith [h.1, h.2]
  have hfcont : ContinuousOn f (Set.Icc 0 r) := by
    refine ContinuousOn.congr (f := fun u : ℝ => u ^ n * φ u) ?_ ?_
    · exact (continuous_pow n).continuousOn.mul
        (hφ.mono (Set.Icc_subset_Icc le_rfl hrδ.le))
    · intro u hu
      exact hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))
  have hpowcont : ContinuousOn (fun u : ℝ => u ^ n) (Set.Icc 0 r) :=
    (continuous_pow n).continuousOn
  have hfInt : IntervalIntegrable f MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    exact hfcont
  have hpowInt : ∀ k : ℝ, IntervalIntegrable (fun u : ℝ => k * u ^ n)
      MeasureTheory.volume 0 r := fun k =>
    (continuousOn_const.mul (continuous_pow n).continuousOn).intervalIntegrable
  have hMlo : ((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)) ≤
      ∫ u in (0 : ℝ)..r, f u := by
    calc ((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))
        = ∫ u in (0 : ℝ)..r, ((1 - η) * c) * u ^ n := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
      _ ≤ ∫ u in (0 : ℝ)..r, f u := by
          apply intervalIntegral.integral_mono_on hrpos.le (hpowInt _) hfInt
          intro u hu
          rw [hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))]
          have h := mul_le_mul_of_nonneg_left (hφbound u hu).1
            (pow_nonneg hu.1 n)
          have e : ((1 - η) * c) * u ^ n = u ^ n * ((1 - η) * c) := by ring
          rw [e]
          exact h
  have hMhi : (∫ u in (0 : ℝ)..r, f u) ≤
      ((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)) := by
    calc (∫ u in (0 : ℝ)..r, f u)
        ≤ ∫ u in (0 : ℝ)..r, ((1 + η) * c) * u ^ n := by
          apply intervalIntegral.integral_mono_on hrpos.le hfInt (hpowInt _)
          intro u hu
          rw [hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))]
          have h := mul_le_mul_of_nonneg_left (hφbound u hu).2
            (pow_nonneg hu.1 n)
          have e : ((1 + η) * c) * u ^ n = u ^ n * ((1 + η) * c) := by ring
          rw [e]
          exact h
      _ = ((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
  have hMpos : 0 < ∫ u in (0 : ℝ)..r, f u := by
    apply lt_of_lt_of_le _ hMlo
    apply mul_pos
    · apply mul_pos _ hc
      linarith [hη4]
    · apply div_pos (pow_pos hrpos _) (by positivity)
  have hpairbound : ∀ u ∈ Set.Icc (0 : ℝ) r, ∀ v ∈ Set.Icc (0 : ℝ) r,
      c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n)) ≤ |f u - f v| ∧
        |f u - f v| ≤ c * |u ^ n - v ^ n| + η * c * (u ^ n - (-v ^ n)) := by
    intro u hu v hv
    have hfu : f u = u ^ n * φ u :=
      hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))
    have hfv : f v = v ^ n * φ v :=
      hf v hv.1 (le_of_lt (lt_of_le_of_lt hv.2 hrδ))
    have hθbound : |u ^ n * (φ u - c) - v ^ n * (φ v - c)| ≤
        η * c * (u ^ n - (-v ^ n)) := by
      have h1 : |u ^ n * (φ u - c)| ≤ η * c * u ^ n := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 n)]
        have h := mul_le_mul_of_nonneg_left (hθ u hu) (pow_nonneg hu.1 n)
        have e : u ^ n * (η * c) = η * c * u ^ n := by ring
        rwa [e] at h
      have h2 : |v ^ n * (φ v - c)| ≤ η * c * v ^ n := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hv.1 n)]
        have h := mul_le_mul_of_nonneg_left (hθ v hv) (pow_nonneg hv.1 n)
        have e : v ^ n * (η * c) = η * c * v ^ n := by ring
        rwa [e] at h
      have h3 := auxTri (u ^ n * (φ u - c)) (-(v ^ n * (φ v - c)))
      rw [abs_neg] at h3
      have e : u ^ n * (φ u - c) + -(v ^ n * (φ v - c)) =
          u ^ n * (φ u - c) - v ^ n * (φ v - c) := by ring
      rw [e] at h3
      have e2 : η * c * (u ^ n - (-v ^ n)) = η * c * u ^ n + η * c * v ^ n := by
        ring
      rw [e2]
      linarith [h1, h2, h3]
    have hdecomp : f u - f v =
        c * (u ^ n - v ^ n) + (u ^ n * (φ u - c) - v ^ n * (φ v - c)) := by
      rw [hfu, hfv]
      ring
    have hupper : |f u - f v| ≤
        c * |u ^ n - v ^ n| + η * c * (u ^ n - (-v ^ n)) := by
      rw [hdecomp]
      have h := auxTri (c * (u ^ n - v ^ n))
        (u ^ n * (φ u - c) - v ^ n * (φ v - c))
      rw [abs_mul, abs_of_pos hc] at h
      linarith [h, hθbound]
    have hlower : c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n)) ≤
        |f u - f v| := by
      have hdecomp2 : c * (u ^ n - v ^ n) =
          (f u - f v) + (-(u ^ n * (φ u - c) - v ^ n * (φ v - c))) := by
        rw [hdecomp]
        ring
      have h := auxTri (f u - f v)
        (-(u ^ n * (φ u - c) - v ^ n * (φ v - c)))
      rw [← hdecomp2, abs_mul, abs_of_pos hc, abs_neg] at h
      linarith [h, hθbound]
    exact ⟨hlower, hupper⟩
  have hOuterRhsCont : ContinuousOn
      (fun u : ℝ => ∫ v in (0 : ℝ)..r,
        (c * |u ^ n - v ^ n| - (-(η * c * (u ^ n - (-v ^ n))))))
      (Set.Icc 0 r) := by
    apply ContinuousOn.congr _ (fun u _ => auxInnerCompute u)
    apply ContinuousOn.sub
    · exact (auxPairCont hrpos.le hpowcont).const_mul c
    · exact (continuousOn_const.mul
        ((continuousOn_const.mul hpowcont).sub
          continuousOn_const.neg)).neg
  have hOuterLhsCont : ContinuousOn
      (fun u : ℝ => ∫ v in (0 : ℝ)..r,
        (c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n))))
      (Set.Icc 0 r) := by
    apply ContinuousOn.congr _ (fun u _ => auxInnerComputeL u)
    apply ContinuousOn.sub
    · exact (auxPairCont hrpos.le hpowcont).const_mul c
    · exact continuousOn_const.mul
        ((continuousOn_const.mul hpowcont).sub continuousOn_const.neg)
  have hPairCont : ContinuousOn
      (fun u : ℝ => ∫ v in (0 : ℝ)..r, |f u - f v|) (Set.Icc 0 r) :=
    auxPairCont hrpos.le hfcont
  have hIntOfCont : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc 0 r) →
      IntervalIntegrable g MeasureTheory.volume 0 r := by
    intro g hg
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    exact hg
  have hInnerInt : ∀ u : ℝ, IntervalIntegrable
      (fun v : ℝ => |f u - f v|) MeasureTheory.volume 0 r := by
    intro u
    apply hIntOfCont
    exact (continuousOn_const.sub hfcont).abs
  have hInnerRhsInt : ∀ u : ℝ, IntervalIntegrable
      (fun v : ℝ => c * |u ^ n - v ^ n| - (-(η * c * (u ^ n - (-v ^ n)))))
      MeasureTheory.volume 0 r := by
    intro u
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.mul ((continuousOn_const.sub
      (continuous_pow n).continuousOn).abs)).sub
      ((continuousOn_const.mul (continuousOn_const.sub
        (continuous_pow n).continuousOn.neg)).neg)
  have hInnerLhsInt : ∀ u : ℝ, IntervalIntegrable
      (fun v : ℝ => c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n)))
      MeasureTheory.volume 0 r := by
    intro u
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.mul ((continuousOn_const.sub
      (continuous_pow n).continuousOn).abs)).sub
      (continuousOn_const.mul (continuousOn_const.sub
        (continuous_pow n).continuousOn.neg))
  have hDup : (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v|) ≤
      c * (2 * (n : ℝ) * r ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) +
        η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1)) := by
    calc (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v|)
        ≤ ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r,
            (c * |u ^ n - v ^ n| - (-(η * c * (u ^ n - (-v ^ n))))) := by
          apply intervalIntegral.integral_mono_on hrpos.le
            (hIntOfCont hPairCont) (hIntOfCont hOuterRhsCont)
          intro u hu
          apply intervalIntegral.integral_mono_on hrpos.le
            (hInnerInt u) (hInnerRhsInt u)
          intro v hv
          have h := (hpairbound u hu v hv).2
          linarith [h]
      _ = ∫ u in (0 : ℝ)..r,
            (c * (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
              (-1) * (η * c * (r * u ^ n - (-(r ^ (n + 1) / ((n : ℝ) + 1)))))) := by
          apply intervalIntegral.integral_congr
          intro u hu
          show (∫ v in (0 : ℝ)..r,
              (c * |u ^ n - v ^ n| - (-(η * c * (u ^ n - (-v ^ n)))))) =
            c * (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
              (-1) * (η * c * (r * u ^ n -
                (-(r ^ (n + 1) / ((n : ℝ) + 1)))))
          rw [auxInnerCompute u]
          ring
      _ = c * (2 * (n : ℝ) * r ^ (n + 2) /
              (((n : ℝ) + 1) * ((n : ℝ) + 2))) -
            (-1) * (η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1))) :=
          auxOuterCompute hrpos.le (-1)
      _ = c * (2 * (n : ℝ) * r ^ (n + 2) /
              (((n : ℝ) + 1) * ((n : ℝ) + 2))) +
            η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1)) := by ring
  have hDlo : c * (2 * (n : ℝ) * r ^ (n + 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2))) -
        η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1)) ≤
      ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v| := by
    calc c * (2 * (n : ℝ) * r ^ (n + 2) /
            (((n : ℝ) + 1) * ((n : ℝ) + 2))) -
          η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1))
        = ∫ u in (0 : ℝ)..r,
            (c * (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
              1 * (η * c * (r * u ^ n - (-(r ^ (n + 1) / ((n : ℝ) + 1)))))) := by
          rw [auxOuterCompute hrpos.le 1]
          ring
      _ = ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r,
            (c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n))) := by
          apply intervalIntegral.integral_congr
          intro u hu
          show c * (∫ v in (0 : ℝ)..r, |u ^ n - v ^ n|) -
              1 * (η * c * (r * u ^ n -
                (-(r ^ (n + 1) / ((n : ℝ) + 1))))) =
            ∫ v in (0 : ℝ)..r,
              (c * |u ^ n - v ^ n| - η * c * (u ^ n - (-v ^ n)))
          rw [auxInnerComputeL u]
          ring
      _ ≤ ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v| := by
          apply intervalIntegral.integral_mono_on hrpos.le
            (hIntOfCont hOuterLhsCont) (hIntOfCont hPairCont)
          intro u hu
          apply intervalIntegral.integral_mono_on hrpos.le
            (hInnerLhsInt u) (hInnerInt u)
          intro v hv
          exact (hpairbound u hu v hv).1
  have hDnonneg : 0 ≤ ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v| := by
    apply intervalIntegral.integral_nonneg hrpos.le
    intro u hu
    apply intervalIntegral.integral_nonneg hrpos.le
    intro v hv
    exact abs_nonneg _
  set t : ℝ := (n : ℝ) / ((n : ℝ) + 2) with htdef
  have ht0 : 0 ≤ t := by
    rw [htdef]
    positivity
  have ht1 : t < 1 := by
    rw [htdef, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hη1 : (1 : ℝ) - η ≠ 0 := by linarith [hη4]
  have hK : (0 : ℝ) < 2 * c * r ^ (n + 2) / ((n : ℝ) + 1) := by positivity
  have hDupEq : c * (2 * (n : ℝ) * r ^ (n + 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2))) +
        η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1)) =
      (t + η) * (2 * c * r ^ (n + 2) / ((n : ℝ) + 1)) := by
    rw [htdef]
    field_simp
  have hDloEq : c * (2 * (n : ℝ) * r ^ (n + 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2))) -
        η * c * (2 * r ^ (n + 2) / ((n : ℝ) + 1)) =
      (t - η) * (2 * c * r ^ (n + 2) / ((n : ℝ) + 1)) := by
    rw [htdef]
    field_simp
  have hdenpos : (0 : ℝ) < 2 * r * ∫ u in (0 : ℝ)..r, f u := by positivity
  have hGupper : (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v|) /
        (2 * r * ∫ u in (0 : ℝ)..r, f u) ≤ (t + η) / (1 - η) := by
    rw [div_le_iff₀ hdenpos]
    have hMlo2 : 2 * r * (((1 - η) * c) *
        (r ^ (n + 1) / ((n : ℝ) + 1))) ≤
        2 * r * ∫ u in (0 : ℝ)..r, f u :=
      mul_le_mul_of_nonneg_left hMlo (by positivity)
    have hcoef : (0 : ℝ) ≤ (t + η) / (1 - η) := by
      apply div_nonneg (by linarith [ht0, hη]) (by linarith [hη4])
    calc (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v|)
        ≤ (t + η) * (2 * c * r ^ (n + 2) / ((n : ℝ) + 1)) := by
          rwa [hDupEq] at hDup
      _ = (t + η) / (1 - η) *
            (2 * r * (((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)))) := by
          have hpow : r ^ (n + 2) = r * r ^ (n + 1) := pow_succ' r (n + 1)
          rw [hpow]
          field_simp
      _ ≤ (t + η) / (1 - η) * (2 * r * ∫ u in (0 : ℝ)..r, f u) :=
          mul_le_mul_of_nonneg_left hMlo2 hcoef
  have hGlower : (t - η) / (1 + η) ≤
      (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v|) /
        (2 * r * ∫ u in (0 : ℝ)..r, f u) := by
    rw [le_div_iff₀ hdenpos]
    by_cases hsign : 0 ≤ t - η
    · have hMhi2 : 2 * r * ∫ u in (0 : ℝ)..r, f u ≤
          2 * r * (((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hMhi (by positivity)
      have hcoef : (0 : ℝ) ≤ (t - η) / (1 + η) :=
        div_nonneg hsign (by linarith [hη])
      calc (t - η) / (1 + η) * (2 * r * ∫ u in (0 : ℝ)..r, f u)
          ≤ (t - η) / (1 + η) *
              (2 * r * (((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left hMhi2 hcoef
        _ = (t - η) * (2 * c * r ^ (n + 2) / ((n : ℝ) + 1)) := by
            have hpow : r ^ (n + 2) = r * r ^ (n + 1) := pow_succ' r (n + 1)
            rw [hpow]
            field_simp
        _ ≤ ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |f u - f v| := by
            rwa [hDloEq] at hDlo
    · have hcoef : (t - η) / (1 + η) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (by linarith [hη])
      have hle0 : (t - η) / (1 + η) *
          (2 * r * ∫ u in (0 : ℝ)..r, f u) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef hdenpos.le
      linarith [hle0, hDnonneg]
  have hupperdiff : (t + η) / (1 - η) ≤ t + 4 * η := by
    rw [div_le_iff₀ (by linarith [hη4] : (0 : ℝ) < 1 - η)]
    nlinarith [mul_pos hη (show (0 : ℝ) < 3 - t - 4 * η by linarith [ht1, hη4])]
  have hlowerdiff : t - 2 * η ≤ (t - η) / (1 + η) := by
    rw [le_div_iff₀ (by linarith [hη] : (0 : ℝ) < 1 + η)]
    nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ 1 - t + 2 * η by linarith [ht1, hη])]
  rw [dist_eq_norm, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hGupper, hGlower, hupperdiff, hlowerdiff, hηε, hε]

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedGiniIndexLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, |‖L (1 + ((u : ℝ) : ℂ))‖ - ‖L (1 + ((v : ℝ) : ℂ))‖|) / (2 * r * ∫ u in (0 : ℝ)..r, ‖L (1 + ((u : ℝ) : ℂ))‖)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((Module.finrank ℤ E.toAffine.Point : ℝ) / ((Module.finrank ℤ E.toAffine.Point : ℝ) + 2))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hGini, L', hL'mer, hL'agree⟩ := h E
  refine ⟨L', ⟨hL'mer, hL'agree⟩, ?_⟩
  have hsubmer : MeromorphicOn (L - L') U :=
    hLmer.sub (fun x _ => hL'mer x)
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_open : IsOpen {b : ℂ | (3 / 2 : ℝ) < b.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hUopen.mem_nhds hs0U),
      nhdsWithin_le_nhds (hre_open.mem_nhds hs0re)]
      with w hwU hwre
    simp [hLagree w hwU hwre, hL'agree w hwre]
  have htop_1 : meromorphicOrderAt (L - L') 1 = ⊤ := by
    by_contra hne'
    exact (hsubmer.meromorphicOrderAt_ne_top_of_isPreconnected
      hUconn.isPreconnected h1U hs0U hne') htop_s0
  have heq : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L' := by
    have h0 := meromorphicOrderAt_eq_top_iff.mp htop_1
    filter_upwards [h0] with w hw
    simpa [sub_eq_zero] using hw
  have horder : meromorphicOrderAt L' 1 = meromorphicOrderAt L 1 :=
    meromorphicOrderAt_congr heq.symm
  set n : ℕ := analyticOrderNatAt L 1 with hn
  have horder_ne_top : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 : ∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w = 0 :=
      htop.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw1, hw2⟩ := (h1.and hne).exists
    exact hw2 hw1
  obtain ⟨g, hg_analytic, hg_ne, hfact⟩ :=
    hLanalytic.analyticOrderAt_eq_natCast.mp
      (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  have hc : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, dist w 1 < δ →
      L w = (w - 1) ^ n • g w ∧ AnalyticAt ℂ g w := by
    have h1 : ∀ᶠ w : ℂ in nhds (1 : ℂ), L w = (w - 1) ^ n • g w := hfact
    have h2 : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ g w :=
      hg_analytic.eventually_analyticAt
    have hall := h1.and h2
    rw [Metric.eventually_nhds_iff] at hall
    obtain ⟨δ, hδpos, hδ⟩ := hall
    exact ⟨δ, hδpos, hδ⟩
  have hdist_of_mem : ∀ u : ℝ, 0 ≤ u → u ≤ δ / 2 →
      dist (1 + ((u : ℝ) : ℂ)) 1 < δ := by
    intro u hu0 huδ
    have hdist : dist (1 + ((u : ℝ) : ℂ)) 1 = u := by
      rw [dist_eq_norm]
      simp [abs_of_nonneg hu0]
    rw [hdist]
    linarith [hδpos]
  have hφcont : ContinuousOn (fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖)
      (Set.Icc 0 (δ / 2)) := by
    intro u hu
    have hgana : AnalyticAt ℂ g (1 + ((u : ℝ) : ℂ)) :=
      (hδ _ (hdist_of_mem u hu.1 hu.2)).2
    have hpath : ContinuousAt (fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ)) u := by
      fun_prop
    have hcontu : ContinuousAt (fun u : ℝ => g (1 + ((u : ℝ) : ℂ))) u :=
      hgana.continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ))
        hpath
    exact hcontu.norm.continuousWithinAt
  have hf_eq : ∀ u : ℝ, 0 ≤ u → u ≤ δ / 2 →
      ‖L (1 + ((u : ℝ) : ℂ))‖ = u ^ n * ‖g (1 + ((u : ℝ) : ℂ))‖ := by
    intro u hu0 huδ
    have hfactu : L (1 + ((u : ℝ) : ℂ)) =
        ((1 + ((u : ℝ) : ℂ)) - 1) ^ n • g (1 + ((u : ℝ) : ℂ)) :=
      (hδ _ (hdist_of_mem u hu0 huδ)).1
    rw [hfactu, norm_smul]
    congr 1
    simp [norm_pow, abs_of_nonneg hu0]
  have hlim := auxGini (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have heqR : (n : ℝ) / ((n : ℝ) + 2) = (R : ℝ) / ((R : ℝ) + 2) :=
    tendsto_nhds_unique hlim hGini
  have hnR : n = R := by
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hR2 : ((R : ℝ) + 2) ≠ 0 := by positivity
    field_simp at heqR
    have hcast : (n : ℝ) = (R : ℝ) := by linarith [heqR]
    exact_mod_cast hcast
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
