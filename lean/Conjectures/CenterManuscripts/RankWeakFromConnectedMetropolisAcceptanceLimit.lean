import Mathlib

theorem auxPsiAnti : StrictAnti
    (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  show (2 : ℝ) / (((n + 1 : ℕ) : ℝ) + 2) < 2 / ((n : ℝ) + 2)
  apply div_lt_div_of_pos_left (by norm_num) (by linarith only [hn])
  push_cast
  linarith only [hn]

theorem auxMinMono {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) :
    min a c ≤ min b d := by
  rcases le_total a c with h | h <;> rcases le_total b d with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact h1
  · rw [min_eq_left h, min_eq_right h']
    linarith only [h1, h2, h, h']
  · rw [min_eq_right h, min_eq_left h']
    linarith only [h1, h2, h, h']
  · rw [min_eq_right h, min_eq_right h']
    exact h2

theorem auxMulMin {k a b : ℝ} (hk : 0 ≤ k) :
    k * min a b = min (k * a) (k * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hk)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hk)]

theorem auxMinLip {a b c : ℝ} : |min a c - min b c| ≤ |a - b| := by
  by_cases h1 : a ≤ c <;> by_cases h2 : b ≤ c
  · rw [min_eq_left h1, min_eq_left h2]
  · have hb : c ≤ b := (lt_of_not_ge h2).le
    rw [min_eq_left h1, min_eq_right hb,
      abs_of_nonpos (by linarith only [h1]), abs_sub_comm a b]
    linarith only [hb, le_abs_self (b - a)]
  · have ha : c ≤ a := (lt_of_not_ge h1).le
    rw [min_eq_right ha, min_eq_left h2,
      abs_of_nonneg (by linarith only [h2])]
    linarith only [h2, ha, le_abs_self (a - b)]
  · have ha : c ≤ a := (lt_of_not_ge h1).le
    have hb : c ≤ b := (lt_of_not_ge h2).le
    rw [min_eq_right ha, min_eq_right hb]
    simp

theorem auxInnerMin {n : ℕ} {r u : ℝ} (hu0 : 0 ≤ u) (hur : u ≤ r) :
    (∫ v in 0..r, min (u ^ n) (v ^ n)) =
      u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n := by
  have hcont : Continuous (fun v : ℝ => min (u ^ n) (v ^ n)) :=
    continuous_const.min (continuous_pow n)
  have hIntR : IntervalIntegrable (fun v : ℝ => min (u ^ n) (v ^ n))
      MeasureTheory.volume 0 r := hcont.intervalIntegrable 0 r
  have hIntU : IntervalIntegrable (fun v : ℝ => min (u ^ n) (v ^ n))
      MeasureTheory.volume 0 u := hcont.intervalIntegrable 0 u
  have hsplit : (∫ v in 0..r, min (u ^ n) (v ^ n)) =
      (∫ v in 0..u, min (u ^ n) (v ^ n)) +
        ∫ v in u..r, min (u ^ n) (v ^ n) := by
    have h := intervalIntegral.integral_interval_sub_left hIntR hIntU
    linarith only [h]
  have hleft : (∫ v in 0..u, min (u ^ n) (v ^ n)) =
      u ^ (n + 1) / ((n : ℝ) + 1) := by
    have hcong : (∫ v in 0..u, min (u ^ n) (v ^ n)) =
        ∫ v in 0..u, v ^ n := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hu0] at hv
      exact min_eq_right (pow_le_pow_left₀ hv.1 hv.2 n)
    rw [hcong, integral_pow]
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
    rw [h0, sub_zero]
  have hright : (∫ v in u..r, min (u ^ n) (v ^ n)) =
      (r - u) * u ^ n := by
    have hcong : (∫ v in u..r, min (u ^ n) (v ^ n)) =
        ∫ v in u..r, u ^ n := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hur] at hv
      exact min_eq_left (pow_le_pow_left₀ hu0 hv.1 n)
    rw [hcong, intervalIntegral.integral_const, smul_eq_mul]
  rw [hsplit, hleft, hright]

theorem auxModelMin {n : ℕ} {r : ℝ} :
    (∫ u in 0..r, (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n)) =
      2 * r ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [hn]
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn]
  have hcong : (∫ u in 0..r,
        (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n)) =
      ∫ u in 0..r, (r * u ^ n -
        ((n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    show u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n =
      r * u ^ n - ((n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1)
    have hpow : u ^ (n + 1) = u * u ^ n := pow_succ' u n
    rw [hpow]
    field_simp
    ring
  have hInt1 : IntervalIntegrable (fun u : ℝ => r * u ^ n)
      MeasureTheory.volume 0 r :=
    (continuousOn_const.mul (continuous_pow n).continuousOn).intervalIntegrable
  have hInt2 : IntervalIntegrable
      (fun u : ℝ => ((n : ℝ) / ((n : ℝ) + 1)) * u ^ (n + 1))
      MeasureTheory.volume 0 r :=
    (continuousOn_const.mul
      (continuous_pow (n + 1)).continuousOn).intervalIntegrable
  have hpowr : r ^ (n + 2) = r * r ^ (n + 1) := pow_succ' r (n + 1)
  rw [hcong, intervalIntegral.integral_sub hInt1 hInt2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
  have h0' : (0 : ℝ) ^ (n + 1 + 1) = 0 := zero_pow (by omega)
  rw [h0, h0', sub_zero, sub_zero, hpowr]
  field_simp
  push_cast
  ring

theorem auxAcc {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hφ : ContinuousOn φ (Set.Icc 0 δ)) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto
      (fun r : ℝ => (∫ u in 0..r,
        ∫ v in 0..r, min (f u) (f v)) /
        (r * ∫ v in 0..r, f v))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((2 : ℝ) / ((n : ℝ) + 2))) := by
  set ψ : ℝ := (2 : ℝ) / ((n : ℝ) + 2) with hψdef
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [hn]
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn]
  have hψpos : 0 < ψ := div_pos (by norm_num) hn2
  have hψle : ψ ≤ 1 := by
    rw [hψdef, div_le_one hn2]
    linarith only [hn]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / 4) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by linarith only [hε])
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousWithinAt_iff.mp
    (hφ 0 ⟨le_rfl, hδ.le⟩) (η * c) (mul_pos hη hc)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, ?_⟩
  intro r hr hdist
  have hrpos : 0 < r := hr
  have hrlt : r < min δ δ₁ := by
    have h : dist r 0 = r := by simp [abs_of_pos hrpos]
    rw [h] at hdist
    exact hdist
  have hrδ : r < δ := lt_of_lt_of_le hrlt (min_le_left δ δ₁)
  have hrδ₁ : r < δ₁ := lt_of_lt_of_le hrlt (min_le_right δ δ₁)
  have hφbound : ∀ u ∈ Set.Icc (0 : ℝ) r,
      (1 - η) * c ≤ φ u ∧ φ u ≤ (1 + η) * c := by
    intro u hu
    have huδ : u ∈ Set.Icc (0 : ℝ) δ :=
      ⟨hu.1, le_of_lt (lt_of_le_of_lt hu.2 hrδ)⟩
    have hdistu : dist u 0 < δ₁ := by
      have h : dist u 0 = u := by simp [abs_of_nonneg hu.1]
      rw [h]
      exact lt_of_le_of_lt hu.2 hrδ₁
    have h := hδ₁' huδ hdistu
    rw [hφ0, dist_eq_norm, Real.norm_eq_abs] at h
    have h' := abs_le.mp h.le
    constructor <;> linarith only [h'.1, h'.2]
  have hfcont : ContinuousOn f (Set.Icc 0 r) := by
    refine ContinuousOn.congr (f := fun u : ℝ => u ^ n * φ u) ?_ ?_
    · exact (continuous_pow n).continuousOn.mul
        (hφ.mono (Set.Icc_subset_Icc le_rfl hrδ.le))
    · intro u hu
      exact hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))
  have hfInt : IntervalIntegrable f MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    exact hfcont
  have hpowInt : ∀ k : ℝ, IntervalIntegrable (fun u : ℝ => k * u ^ n)
      MeasureTheory.volume 0 r := fun k =>
    (continuousOn_const.mul (continuous_pow n).continuousOn).intervalIntegrable
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) r,
      ((1 - η) * c) * u ^ n ≤ f u ∧ f u ≤ ((1 + η) * c) * u ^ n := by
    intro u hu
    rw [hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))]
    constructor
    · have h := mul_le_mul_of_nonneg_left (hφbound u hu).1
        (pow_nonneg hu.1 n)
      have e : ((1 - η) * c) * u ^ n = u ^ n * ((1 - η) * c) := by ring
      rw [e]
      exact h
    · have h := mul_le_mul_of_nonneg_left (hφbound u hu).2
        (pow_nonneg hu.1 n)
      have e : ((1 + η) * c) * u ^ n = u ^ n * ((1 + η) * c) := by ring
      rw [e]
      exact h
  have hintpow : ∀ k : ℝ, (∫ v in 0..r, k * v ^ n) =
      k * r ^ (n + 1) / ((n : ℝ) + 1) := by
    intro k
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
    rw [h0]
    push_cast
    rw [sub_zero, mul_div_assoc]
  set T : ℝ := ∫ v in 0..r, f v with hTdef
  have hTlower : (1 - η) * c * r ^ (n + 1) / ((n : ℝ) + 1) ≤ T := by
    calc (1 - η) * c * r ^ (n + 1) / ((n : ℝ) + 1)
        = ∫ v in 0..r, ((1 - η) * c) * v ^ n := by rw [hintpow]
      _ ≤ T := by
          apply intervalIntegral.integral_mono_on hrpos.le
            (hpowInt _) hfInt
          intro v hv
          exact (hpoint v hv).1
  have hTupper : T ≤ (1 + η) * c * r ^ (n + 1) / ((n : ℝ) + 1) := by
    calc T ≤ ∫ v in 0..r, ((1 + η) * c) * v ^ n := by
          apply intervalIntegral.integral_mono_on hrpos.le
            hfInt (hpowInt _)
          intro v hv
          exact (hpoint v hv).2
      _ = (1 + η) * c * r ^ (n + 1) / ((n : ℝ) + 1) := by
          rw [hintpow]
  have h1mη : (0 : ℝ) < 1 - η := by linarith only [hη4]
  have h1pη : (0 : ℝ) < 1 + η := by linarith only [hη]
  have hTpos : 0 < T := by
    apply lt_of_lt_of_le _ hTlower
    apply div_pos _ hn1
    exact mul_pos (mul_pos h1mη hc) (pow_pos hrpos _)
  set α : ℝ := (1 - η) / (1 + η) with hαdef
  set β : ℝ := (1 + η) / (1 - η) with hβdef
  have hαpos : 0 < α := div_pos h1mη h1pη
  have hβpos : 0 < β := div_pos h1pη h1mη
  have hαge : 1 - 3 * η ≤ α := by
    rw [hαdef, le_div_iff₀ h1pη]
    nlinarith only [hη, sq_nonneg η]
  have hβle : β ≤ 1 + 3 * η := by
    rw [hβdef, div_le_iff₀ h1mη]
    nlinarith only [mul_nonneg hη.le
      (show (0 : ℝ) ≤ 1 / 4 - η by linarith only [hη4])]
  have hInnerInt : ∀ u : ℝ, IntervalIntegrable
      (fun v : ℝ => min (f u) (f v)) MeasureTheory.volume 0 r := by
    intro u
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    exact (continuous_fst.min continuous_snd).comp_continuousOn
      (continuousOn_const.prodMk hfcont)
  have hInnerBound : ∀ u ∈ Set.Icc (0 : ℝ) r,
      ((1 - η) * c) *
          (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n) ≤
        ∫ v in 0..r, min (f u) (f v) ∧
      (∫ v in 0..r, min (f u) (f v)) ≤
        ((1 + η) * c) *
          (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n) := by
    intro u hu
    have hmodelInt : ∀ k : ℝ, IntervalIntegrable
        (fun v : ℝ => k * min (u ^ n) (v ^ n))
        MeasureTheory.volume 0 r := fun k =>
      (continuous_const.mul
        (continuous_const.min (continuous_pow n))).intervalIntegrable 0 r
    constructor
    · calc ((1 - η) * c) *
            (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n)
          = ∫ v in 0..r, ((1 - η) * c) * min (u ^ n) (v ^ n) := by
            rw [intervalIntegral.integral_const_mul,
              auxInnerMin hu.1 hu.2]
        _ ≤ ∫ v in 0..r, min (f u) (f v) := by
            apply intervalIntegral.integral_mono_on hrpos.le
              (hmodelInt _) (hInnerInt u)
            intro v hv
            rw [auxMulMin (mul_nonneg h1mη.le hc.le)]
            exact auxMinMono (hpoint u hu).1 (hpoint v hv).1
    · calc (∫ v in 0..r, min (f u) (f v))
          ≤ ∫ v in 0..r, ((1 + η) * c) * min (u ^ n) (v ^ n) := by
            apply intervalIntegral.integral_mono_on hrpos.le
              (hInnerInt u) (hmodelInt _)
            intro v hv
            rw [auxMulMin (mul_nonneg h1pη.le hc.le)]
            exact auxMinMono (hpoint u hu).2 (hpoint v hv).2
        _ = ((1 + η) * c) *
            (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n) := by
            rw [intervalIntegral.integral_const_mul,
              auxInnerMin hu.1 hu.2]
  have hcontNum : ContinuousOn
      (fun u : ℝ => ∫ v in 0..r, min (f u) (f v)) (Set.Icc 0 r) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro ε' hε'
    have hfcontu : ContinuousWithinAt f (Set.Icc 0 r) u := hfcont u hu
    rw [Metric.continuousWithinAt_iff] at hfcontu
    obtain ⟨δ₂, hδ₂, hδ₂'⟩ := hfcontu (ε' / (r + 1))
      (div_pos hε' (by linarith only [hrpos]))
    refine ⟨δ₂, hδ₂, ?_⟩
    intro u' hu' hdistu'
    have hfd := hδ₂' hu' hdistu'
    have hsub : (∫ v in 0..r, min (f u') (f v)) -
        (∫ v in 0..r, min (f u) (f v)) =
        ∫ v in 0..r, (min (f u') (f v) - min (f u) (f v)) :=
      (intervalIntegral.integral_sub (hInnerInt u') (hInnerInt u)).symm
    calc dist (∫ v in 0..r, min (f u') (f v))
          (∫ v in 0..r, min (f u) (f v))
        = ‖∫ v in 0..r, (min (f u') (f v) - min (f u) (f v))‖ := by
          rw [dist_eq_norm, hsub]
      _ ≤ dist (f u') (f u) * |r - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro v hv
          rw [Real.norm_eq_abs, dist_eq_norm, Real.norm_eq_abs]
          exact auxMinLip
      _ < ε' := by
          rw [sub_zero, abs_of_pos hrpos]
          have hmul := mul_lt_mul_of_pos_right hfd
            (show (0 : ℝ) < r + 1 by linarith only [hrpos])
          rw [div_mul_cancel₀ ε'
            (show r + 1 ≠ 0 by linarith only [hrpos])] at hmul
          have hge : dist (f u') (f u) * r ≤
              dist (f u') (f u) * (r + 1) := by
            apply mul_le_mul_of_nonneg_left _ dist_nonneg
            linarith only [hrpos]
          linarith only [hmul, hge]
  have hNumInt : IntervalIntegrable
      (fun u : ℝ => ∫ v in 0..r, min (f u) (f v))
      MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    exact hcontNum
  have hboundInt : ∀ k : ℝ, IntervalIntegrable
      (fun u : ℝ => k *
        (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n))
      MeasureTheory.volume 0 r := by
    intro k
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    apply continuousOn_const.mul
    apply ContinuousOn.add
    · exact ((continuous_pow (n + 1)).continuousOn).div_const _
    · exact (continuousOn_const.sub continuousOn_id).mul
        (continuous_pow n).continuousOn
  set M : ℝ := 2 * r ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) with hMdef
  set N : ℝ := ∫ u in 0..r, ∫ v in 0..r, min (f u) (f v) with hNdef
  have hNumBounds : ((1 - η) * c) * M ≤ N ∧ N ≤ ((1 + η) * c) * M := by
    constructor
    · calc ((1 - η) * c) * M
          = ∫ u in 0..r, ((1 - η) * c) *
              (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n) := by
            rw [intervalIntegral.integral_const_mul, auxModelMin]
        _ ≤ N := by
            apply intervalIntegral.integral_mono_on hrpos.le
              (hboundInt _) hNumInt
            intro u hu
            exact (hInnerBound u hu).1
    · calc N ≤ ∫ u in 0..r, ((1 + η) * c) *
              (u ^ (n + 1) / ((n : ℝ) + 1) + (r - u) * u ^ n) := by
            apply intervalIntegral.integral_mono_on hrpos.le
              hNumInt (hboundInt _)
            intro u hu
            exact (hInnerBound u hu).2
        _ = ((1 + η) * c) * M := by
            rw [intervalIntegral.integral_const_mul, auxModelMin]
  have hpowr : r ^ (n + 2) = r * r ^ (n + 1) := pow_succ' r (n + 1)
  have hDbounds : α * ψ ≤ N / (r * T) ∧ N / (r * T) ≤ β * ψ := by
    have hrT : (0 : ℝ) < r * T := mul_pos hrpos hTpos
    constructor
    · rw [le_div_iff₀ hrT]
      calc α * ψ * (r * T)
          ≤ α * ψ * (r * ((1 + η) * c * r ^ (n + 1) /
              ((n : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg hαpos.le hψpos.le)
            exact mul_le_mul_of_nonneg_left hTupper hrpos.le
        _ = ((1 - η) * c) * M := by
            rw [hαdef, hψdef, hMdef, hpowr]
            field_simp
        _ ≤ N := hNumBounds.1
    · rw [div_le_iff₀ hrT]
      calc N ≤ ((1 + η) * c) * M := hNumBounds.2
        _ = β * ψ * (r * ((1 - η) * c * r ^ (n + 1) /
              ((n : ℝ) + 1))) := by
            rw [hβdef, hψdef, hMdef, hpowr]
            field_simp
        _ ≤ β * ψ * (r * T) := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg hβpos.le hψpos.le)
            exact mul_le_mul_of_nonneg_left hTlower hrpos.le
  have hdistψ : dist (N / (r * T)) ψ ≤ 3 * η := by
    rw [dist_eq_norm, Real.norm_eq_abs, abs_le]
    constructor
    · have h1 : (1 - α) * ψ ≤ 3 * η := by
        have h2 : (1 - α) * ψ ≤ (3 * η) * 1 := by
          apply mul_le_mul _ hψle hψpos.le (by linarith only [hη])
          linarith only [hαge]
        linarith only [h2]
      nlinarith only [hDbounds.1, h1]
    · have h1 : (β - 1) * ψ ≤ 3 * η := by
        have h2 : (β - 1) * ψ ≤ (3 * η) * 1 := by
          apply mul_le_mul _ hψle hψpos.le (by linarith only [hη])
          linarith only [hβle]
        linarith only [h2]
      nlinarith only [hDbounds.2, h1]
  apply lt_of_le_of_lt hdistψ
  linarith only [hηε, hε]

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedMetropolisAcceptanceLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (∫ u in 0..r, ∫ v in 0..r, min ‖L (1 + ((u : ℝ) : ℂ))‖ ‖L (1 + ((v : ℝ) : ℂ))‖) / (r * ∫ v in 0..r, ‖L (1 + ((v : ℝ) : ℂ))‖)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 : ℝ) / ((Module.finrank ℤ E.toAffine.Point : ℝ) + 2))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hAcc, L', hL'mer, hL'agree⟩ := h E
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
  have hlim := auxAcc (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have heqR : (2 : ℝ) / ((n : ℝ) + 2) = (2 : ℝ) / ((R : ℝ) + 2) :=
    tendsto_nhds_unique hlim hAcc
  have hnR : n = R := auxPsiAnti.injective heqR
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
