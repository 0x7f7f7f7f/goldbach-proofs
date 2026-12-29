import Mathlib

theorem auxPsiAnti : StrictAnti
    (fun k : ℕ => ((k : ℝ) + 1) * (Nat.factorial k : ℝ) *
      (Nat.factorial (k + 1) : ℝ) /
      (Nat.factorial (2 * k + 2) : ℝ)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have ha : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hF : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hG : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hH : (0 : ℝ) < (Nat.factorial (2 * n + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * n + 2)
  have eG : (Nat.factorial (n + 1) : ℝ) =
      ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have eG2 : (Nat.factorial (n + 1 + 1) : ℝ) =
      ((n : ℝ) + 2) * (Nat.factorial (n + 1) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have eH2 : (Nat.factorial (2 * (n + 1) + 2) : ℝ) =
      (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) *
        (Nat.factorial (2 * n + 2) : ℝ) := by
    have h1 : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by ring
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hH2 : (0 : ℝ) < (Nat.factorial (2 * (n + 1) + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * (n + 1) + 2)
  show (((n + 1 : ℕ) : ℝ) + 1) * (Nat.factorial (n + 1) : ℝ) *
      (Nat.factorial (n + 1 + 1) : ℝ) /
      (Nat.factorial (2 * (n + 1) + 2) : ℝ) <
    ((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
      (Nat.factorial (n + 1) : ℝ) /
      (Nat.factorial (2 * n + 2) : ℝ)
  rw [div_lt_div_iff₀ hH2 hH, eG2, eH2]
  have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by
    push_cast
    ring
  rw [hcast]
  have key : ((n : ℝ) + 2) ^ 2 *
        ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ) *
          (Nat.factorial (2 * n + 2) : ℝ)) <
      ((2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3)) *
        ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ) *
          (Nat.factorial (2 * n + 2) : ℝ)) := by
    apply mul_lt_mul_of_pos_right _ (mul_pos (mul_pos hG hG) hH)
    nlinarith only [ha]
  have eL : ((n : ℝ) + 2) * (Nat.factorial (n + 1) : ℝ) *
        (((n : ℝ) + 2) * (Nat.factorial (n + 1) : ℝ)) *
        (Nat.factorial (2 * n + 2) : ℝ) =
      ((n : ℝ) + 2) ^ 2 *
        ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ) *
          (Nat.factorial (2 * n + 2) : ℝ)) := by ring
  have eR : ((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
        (Nat.factorial (n + 1) : ℝ) *
        ((2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) *
          (Nat.factorial (2 * n + 2) : ℝ)) =
      ((2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3)) *
        ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (n + 1) : ℝ) *
          (Nat.factorial (2 * n + 2) : ℝ)) := by
    rw [← eG]
    ring
  rw [eL, eR]
  exact key

theorem auxPsiPos (n : ℕ) : (0 : ℝ) <
    ((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
      (Nat.factorial (n + 1) : ℝ) /
      (Nat.factorial (2 * n + 2) : ℝ) := by
  apply div_pos _ (by exact_mod_cast Nat.factorial_pos (2 * n + 2))
  apply mul_pos (mul_pos _ (by exact_mod_cast Nat.factorial_pos n))
    (by exact_mod_cast Nat.factorial_pos (n + 1))
  have ha : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith only [ha]

theorem auxPsiLe (n : ℕ) :
    ((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
      (Nat.factorial (n + 1) : ℝ) /
      (Nat.factorial (2 * n + 2) : ℝ) ≤ 1 / 2 := by
  have h := auxPsiAnti.antitone (Nat.zero_le n)
  have h2 : ((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
        (Nat.factorial (n + 1) : ℝ) /
        (Nat.factorial (2 * n + 2) : ℝ) ≤
      ((0 : ℝ) + 1) * (Nat.factorial 0 : ℝ) *
        (Nat.factorial (0 + 1) : ℝ) /
        (Nat.factorial (2 * 0 + 2) : ℝ) := h
  have h0 : ((0 : ℝ) + 1) * (Nat.factorial 0 : ℝ) *
        (Nat.factorial (0 + 1) : ℝ) /
        (Nat.factorial (2 * 0 + 2) : ℝ) = 1 / 2 := by
    norm_num [Nat.factorial]
  rw [h0] at h2
  exact h2

theorem auxBeta (n : ℕ) :
    (∫ u in 0..1, u ^ n * (1 - u) ^ (n + 1)) =
      (Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ) /
        (Nat.factorial (2 * n + 2) : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (n : ℂ) + 1) (t := (n : ℂ) + 2)
    (by
      have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by simp
      rw [hre]
      linarith only [hn])
    (by
      have hre : ((n : ℂ) + 2).re = (n : ℝ) + 2 := by simp
      rw [hre]
      linarith only [hn])
  have hg1 : Complex.Gamma ((n : ℂ) + 1) =
      (Nat.factorial n : ℂ) :=
    Complex.Gamma_nat_eq_factorial n
  have hg2 : Complex.Gamma ((n : ℂ) + 2) =
      (Nat.factorial (n + 1) : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial (n + 1)
    push_cast at h
    convert h using 2
    push_cast
    ring
  have hg3 : Complex.Gamma ((n : ℂ) + 1 + ((n : ℂ) + 2)) =
      (Nat.factorial (2 * n + 2) : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial (2 * n + 2)
    push_cast at h
    convert h using 2
    push_cast
    ring
  rw [hg1, hg2, hg3] at hbeta
  have hIntC : Complex.betaIntegral ((n : ℂ) + 1) ((n : ℂ) + 2) =
      ((∫ u in 0..1, u ^ n * (1 - u) ^ (n + 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro u hu
    show (u : ℂ) ^ ((n : ℂ) + 1 - 1) *
        (1 - (u : ℂ)) ^ ((n : ℂ) + 2 - 1) =
      ((u ^ n * (1 - u) ^ (n + 1) : ℝ) : ℂ)
    have e1 : (n : ℂ) + 1 - 1 = (n : ℂ) := by ring
    have e2 : (n : ℂ) + 2 - 1 = ((n + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [e1, e2, Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast
    ring
  rw [hIntC] at hbeta
  apply Complex.ofReal_injective
  push_cast
  rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (2 * n + 2) :
    (Nat.factorial (2 * n + 2) : ℂ) ≠ 0)]
  linear_combination hbeta.symm

theorem auxModel {r : ℝ} {n : ℕ} (hrpos : 0 < r) :
    (∫ u in 0..r, ((r - u) ^ (n + 1) / ((n : ℝ) + 1)) * u ^ n) =
      (((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
        (Nat.factorial (n + 1) : ℝ) /
        (Nat.factorial (2 * n + 2) : ℝ)) *
        (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [hn]
  have hscale : (∫ u in 0..r, u ^ n * (r - u) ^ (n + 1)) =
      r ^ (2 * n + 2) * (∫ t in 0..1, t ^ n * (1 - t) ^ (n + 1)) := by
    have h := intervalIntegral.integral_comp_mul_left
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := r)
      (f := fun u : ℝ => u ^ n * (r - u) ^ (n + 1)) hrpos.ne'
    simp only [mul_zero, mul_one] at h
    have h2 : (∫ u in 0..r, u ^ n * (r - u) ^ (n + 1)) =
        r * ∫ t in 0..1, (r * t) ^ n * (r - r * t) ^ (n + 1) := by
      rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrpos.ne',
        one_mul]
    calc (∫ u in 0..r, u ^ n * (r - u) ^ (n + 1))
        = r * ∫ t in 0..1, (r * t) ^ n * (r - r * t) ^ (n + 1) := h2
      _ = ∫ t in 0..1, r * ((r * t) ^ n * (r - r * t) ^ (n + 1)) :=
          (intervalIntegral.integral_const_mul r _).symm
      _ = ∫ t in 0..1, r ^ (2 * n + 2) * (t ^ n * (1 - t) ^ (n + 1)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          show r * ((r * t) ^ n * (r - r * t) ^ (n + 1)) =
            r ^ (2 * n + 2) * (t ^ n * (1 - t) ^ (n + 1))
          have e1 : r - r * t = r * (1 - t) := by ring
          rw [e1, mul_pow, mul_pow]
          have e2 : r * (r ^ n * r ^ (n + 1)) = r ^ (2 * n + 2) := by
            calc r * (r ^ n * r ^ (n + 1)) = r ^ (n + 1) * r ^ (n + 1) := by
                  rw [pow_succ]
                  ring
              _ = r ^ (2 * n + 2) := by
                  rw [← pow_add]
                  congr 1
                  ring
          calc r * (r ^ n * t ^ n * (r ^ (n + 1) * (1 - t) ^ (n + 1)))
              = (r * (r ^ n * r ^ (n + 1))) *
                  (t ^ n * (1 - t) ^ (n + 1)) := by ring
            _ = r ^ (2 * n + 2) * (t ^ n * (1 - t) ^ (n + 1)) := by
                rw [e2]
      _ = r ^ (2 * n + 2) * ∫ t in 0..1, t ^ n * (1 - t) ^ (n + 1) :=
          intervalIntegral.integral_const_mul _ _
  have hleft : (∫ u in 0..r, ((r - u) ^ (n + 1) / ((n : ℝ) + 1)) *
        u ^ n) =
      (∫ u in 0..r, u ^ n * (r - u) ^ (n + 1)) / ((n : ℝ) + 1) := by
    have hcong : (∫ u in 0..r, ((r - u) ^ (n + 1) / ((n : ℝ) + 1)) *
          u ^ n) =
        ∫ u in 0..r, (u ^ n * (r - u) ^ (n + 1)) / ((n : ℝ) + 1) := by
      apply intervalIntegral.integral_congr
      intro u hu
      ring
    rw [hcong, intervalIntegral.integral_div]
  rw [hleft, hscale, auxBeta n]
  have hpow : (r ^ (n + 1)) ^ 2 = r ^ (2 * n + 2) := by
    rw [← pow_mul]
    congr 1
    ring
  have hfact : (0 : ℝ) < (Nat.factorial (2 * n + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * n + 2)
  rw [div_pow, hpow]
  field_simp [hn1.ne', hfact.ne']

theorem auxDistBound2 {D ψ α β η : ℝ} (hη : 0 < η)
    (hψpos : 0 < ψ) (hψle : ψ ≤ 1 / 2)
    (hαsq : 1 - 6 * η ≤ α ^ 2) (hβsq : β ^ 2 ≤ 1 + 33 * η / 4)
    (hlo : α ^ 2 * ψ ≤ D) (hhi : D ≤ β ^ 2 * ψ) :
    dist D ψ ≤ 33 * η / 8 := by
  rw [dist_eq_norm, Real.norm_eq_abs, abs_le]
  constructor
  · have h1 : (1 - α ^ 2) * ψ ≤ 3 * η := by
      have h2 : (1 - α ^ 2) * ψ ≤ (6 * η) * (1 / 2) := by
        apply mul_le_mul _ hψle hψpos.le (by linarith only [hη])
        linarith only [hαsq]
      linarith only [h2]
    nlinarith only [hlo, h1, hη]
  · have h1 : (β ^ 2 - 1) * ψ ≤ 33 * η / 8 := by
      have h2 : (β ^ 2 - 1) * ψ ≤ (33 * η / 4) * (1 / 2) := by
        apply mul_le_mul _ hψle hψpos.le (by linarith only [hη])
        linarith only [hβsq]
      linarith only [h2]
    nlinarith only [hhi, h1]

theorem auxConv {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hφ : ContinuousOn φ (Set.Icc 0 δ)) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto
      (fun r : ℝ => (∫ u in 0..r,
        (∫ v in 0..(r - u), f v) * f u) / (∫ v in 0..r, f v) ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
        (Nat.factorial (n + 1) : ℝ) /
        (Nat.factorial (2 * n + 2) : ℝ))) := by
  set ψ : ℝ := ((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
    (Nat.factorial (n + 1) : ℝ) /
    (Nat.factorial (2 * n + 2) : ℝ) with hψdef
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [hn]
  have hψpos : 0 < ψ := auxPsiPos n
  have hψle : ψ ≤ 1 / 2 := auxPsiLe n
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / 8) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by linarith only [hε])
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 8 := min_le_right _ _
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
  have hfInt : ∀ a b : ℝ, 0 ≤ a → b ≤ r → a ≤ b →
      IntervalIntegrable f MeasureTheory.volume a b := by
    intro a b ha hb hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfcont.mono (Set.Icc_subset_Icc ha hb)
  have hpowInt : ∀ (k : ℝ) (a b : ℝ),
      IntervalIntegrable (fun u : ℝ => k * u ^ n)
        MeasureTheory.volume a b := fun k a b =>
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
  have hintpow : ∀ (k u : ℝ), (∫ v in 0..u, k * v ^ n) =
      k * u ^ (n + 1) / ((n : ℝ) + 1) := by
    intro k u
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
    rw [h0]
    push_cast
    rw [sub_zero, mul_div_assoc]
  have hAbound : ∀ u ∈ Set.Icc (0 : ℝ) r,
      (1 - η) * c * u ^ (n + 1) / ((n : ℝ) + 1) ≤ ∫ v in 0..u, f v ∧
      (∫ v in 0..u, f v) ≤ (1 + η) * c * u ^ (n + 1) / ((n : ℝ) + 1) := by
    intro u hu
    constructor
    · calc (1 - η) * c * u ^ (n + 1) / ((n : ℝ) + 1)
          = ∫ v in 0..u, ((1 - η) * c) * v ^ n := by
            rw [hintpow]
        _ ≤ ∫ v in 0..u, f v := by
            apply intervalIntegral.integral_mono_on hu.1 (hpowInt _ _ _)
              (hfInt 0 u le_rfl hu.2 hu.1)
            intro v hv
            exact (hpoint v ⟨hv.1, le_trans hv.2 hu.2⟩).1
    · calc (∫ v in 0..u, f v)
          ≤ ∫ v in 0..u, ((1 + η) * c) * v ^ n := by
            apply intervalIntegral.integral_mono_on hu.1
              (hfInt 0 u le_rfl hu.2 hu.1) (hpowInt _ _ _)
            intro v hv
            exact (hpoint v ⟨hv.1, le_trans hv.2 hu.2⟩).2
        _ = (1 + η) * c * u ^ (n + 1) / ((n : ℝ) + 1) := by
            rw [hintpow]
  set T : ℝ := ∫ v in 0..r, f v with hTdef
  have hrIcc : r ∈ Set.Icc (0 : ℝ) r := ⟨hrpos.le, le_rfl⟩
  have hTlower : (1 - η) * c * r ^ (n + 1) / ((n : ℝ) + 1) ≤ T :=
    (hAbound r hrIcc).1
  have hTupper : T ≤ (1 + η) * c * r ^ (n + 1) / ((n : ℝ) + 1) :=
    (hAbound r hrIcc).2
  have h1mη : (0 : ℝ) < 1 - η := by linarith only [hη4]
  have h1pη : (0 : ℝ) < 1 + η := by linarith only [hη]
  have hTpos : 0 < T := by
    apply lt_of_lt_of_le _ hTlower
    apply div_pos _ hn1
    apply mul_pos _ (pow_pos hrpos _)
    exact mul_pos h1mη hc
  have hTnonneg : 0 ≤ T := hTpos.le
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
  have hαsq : 1 - 6 * η ≤ α ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith only [hη4] :
      (0 : ℝ) ≤ 1 - 3 * η) hαge 2
    nlinarith only [h, sq_nonneg η]
  have hβsq : β ^ 2 ≤ 1 + 33 * η / 4 := by
    have h := pow_le_pow_left₀ hβpos.le hβle 2
    have hηη : η * η ≤ η / 4 := by
      have h2 := mul_le_mul_of_nonneg_left hη4 hη.le
      linarith only [h2]
    nlinarith only [h, hηη]
  have hAcont : ContinuousOn (fun u : ℝ => ∫ v in 0..u, f v)
      (Set.Icc 0 r) := by
    have hIntOn : MeasureTheory.IntegrableOn f (Set.Icc 0 r)
        MeasureTheory.volume := hfcont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive hIntOn
    refine h.congr ?_
    intro u hu
    show (∫ v in 0..u, f v) = ∫ t in Set.Ioc 0 u, f t
    exact intervalIntegral.integral_of_le hu.1
  have hNInt : IntervalIntegrable
      (fun u : ℝ => (∫ v in 0..(r - u), f v) * f u)
      MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    apply ContinuousOn.mul _ hfcont
    apply hAcont.comp _ (fun u hu => ⟨by linarith only [hu.2],
      by linarith only [hu.1]⟩)
    exact continuousOn_const.sub continuousOn_id
  have hboundInt : ∀ K : ℝ, IntervalIntegrable
      (fun u : ℝ => K * (((r - u) ^ (n + 1) / ((n : ℝ) + 1)) * u ^ n))
      MeasureTheory.volume 0 r := by
    intro K
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    apply continuousOn_const.mul
    apply ContinuousOn.mul _ (continuous_pow n).continuousOn
    apply ContinuousOn.div_const
    exact (continuousOn_const.sub continuousOn_id).pow (n + 1)
  have hmodel : (∫ u in 0..r,
        ((r - u) ^ (n + 1) / ((n : ℝ) + 1)) * u ^ n) =
      ψ * (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2 := auxModel hrpos
  have hNbounds :
      (1 - η) ^ 2 * c ^ 2 * (ψ * (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2) ≤
        ∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u ∧
      (∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u) ≤
        (1 + η) ^ 2 * c ^ 2 * (ψ * (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2) := by
    constructor
    · calc (1 - η) ^ 2 * c ^ 2 *
            (ψ * (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2)
          = ∫ u in 0..r, ((1 - η) ^ 2 * c ^ 2) *
              (((r - u) ^ (n + 1) / ((n : ℝ) + 1)) * u ^ n) := by
            rw [intervalIntegral.integral_const_mul, hmodel]
        _ ≤ ∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u := by
            apply intervalIntegral.integral_mono_on hrpos.le
              (hboundInt _) hNInt
            intro u hu
            have hru : r - u ∈ Set.Icc (0 : ℝ) r :=
              ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
            have hA := (hAbound (r - u) hru).1
            have hfu := (hpoint u hu).1
            have hAlow_nonneg : (0 : ℝ) ≤
                (1 - η) * c * (r - u) ^ (n + 1) / ((n : ℝ) + 1) := by
              apply div_nonneg _ hn1.le
              apply mul_nonneg _ (pow_nonneg hru.1 _)
              exact mul_nonneg h1mη.le hc.le
            have hflow_nonneg : (0 : ℝ) ≤ ((1 - η) * c) * u ^ n :=
              mul_nonneg (mul_nonneg h1mη.le hc.le) (pow_nonneg hu.1 n)
            have hmul := mul_le_mul hA hfu hflow_nonneg
              (le_trans hAlow_nonneg hA)
            have e : ((1 - η) ^ 2 * c ^ 2) *
                  (((r - u) ^ (n + 1) / ((n : ℝ) + 1)) * u ^ n) =
                ((1 - η) * c * (r - u) ^ (n + 1) / ((n : ℝ) + 1)) *
                  (((1 - η) * c) * u ^ n) := by ring
            rw [e]
            exact hmul
    · calc (∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u)
          ≤ ∫ u in 0..r, ((1 + η) ^ 2 * c ^ 2) *
              (((r - u) ^ (n + 1) / ((n : ℝ) + 1)) * u ^ n) := by
            apply intervalIntegral.integral_mono_on hrpos.le
              hNInt (hboundInt _)
            intro u hu
            have hru : r - u ∈ Set.Icc (0 : ℝ) r :=
              ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
            have hA := (hAbound (r - u) hru).2
            have hfu := (hpoint u hu).2
            have hf_nonneg : (0 : ℝ) ≤ f u := by
              apply le_trans _ (hpoint u hu).1
              exact mul_nonneg (mul_nonneg h1mη.le hc.le)
                (pow_nonneg hu.1 n)
            have hAup_nonneg : (0 : ℝ) ≤
                (1 + η) * c * (r - u) ^ (n + 1) / ((n : ℝ) + 1) := by
              apply div_nonneg _ hn1.le
              apply mul_nonneg _ (pow_nonneg hru.1 _)
              exact mul_nonneg h1pη.le hc.le
            have hmul := mul_le_mul hA hfu hf_nonneg hAup_nonneg
            have e : ((1 + η) ^ 2 * c ^ 2) *
                  (((r - u) ^ (n + 1) / ((n : ℝ) + 1)) * u ^ n) =
                ((1 + η) * c * (r - u) ^ (n + 1) / ((n : ℝ) + 1)) *
                  (((1 + η) * c) * u ^ n) := by ring
            rw [e]
            exact hmul
        _ = (1 + η) ^ 2 * c ^ 2 *
            (ψ * (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2) := by
            rw [intervalIntegral.integral_const_mul, hmodel]
  have hDbounds : α ^ 2 * ψ ≤
        (∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u) / T ^ 2 ∧
      (∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u) / T ^ 2 ≤
        β ^ 2 * ψ := by
    have hT2pos : (0 : ℝ) < T ^ 2 := pow_pos hTpos 2
    constructor
    · rw [le_div_iff₀ hT2pos]
      calc α ^ 2 * ψ * T ^ 2
          ≤ α ^ 2 * ψ *
              ((1 + η) * c * r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (pow_nonneg hαpos.le 2) hψpos.le)
            exact pow_le_pow_left₀ hTnonneg hTupper 2
        _ = (1 - η) ^ 2 * c ^ 2 *
              (ψ * (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2) := by
            rw [hαdef]
            field_simp [h1pη.ne', hn1.ne']
        _ ≤ ∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u :=
            hNbounds.1
    · rw [div_le_iff₀ hT2pos]
      calc (∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u)
          ≤ (1 + η) ^ 2 * c ^ 2 *
              (ψ * (r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2) := hNbounds.2
        _ = β ^ 2 * ψ *
              ((1 - η) * c * r ^ (n + 1) / ((n : ℝ) + 1)) ^ 2 := by
            rw [hβdef]
            field_simp [h1mη.ne', hn1.ne']
        _ ≤ β ^ 2 * ψ * T ^ 2 := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (pow_nonneg hβpos.le 2) hψpos.le)
            apply pow_le_pow_left₀ _ hTlower 2
            apply div_nonneg _ hn1.le
            apply mul_nonneg _ (pow_nonneg hrpos.le _)
            exact mul_nonneg h1mη.le hc.le
  have hdistψ : dist
      ((∫ u in 0..r, (∫ v in 0..(r - u), f v) * f u) / T ^ 2) ψ ≤
      33 * η / 8 :=
    auxDistBound2 hη hψpos hψle hαsq hβsq hDbounds.1 hDbounds.2
  apply lt_of_le_of_lt hdistψ
  linarith only [hηε, hε]

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedConvolutionSumLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (∫ u in 0..r, (∫ v in 0..(r - u), ‖L (1 + ((v : ℝ) : ℂ))‖) * ‖L (1 + ((u : ℝ) : ℂ))‖) / (∫ v in 0..r, ‖L (1 + ((v : ℝ) : ℂ))‖) ^ 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (((Module.finrank ℤ E.toAffine.Point : ℝ) + 1) * (Nat.factorial (Module.finrank ℤ E.toAffine.Point) : ℝ) * (Nat.factorial (Module.finrank ℤ E.toAffine.Point + 1) : ℝ) / (Nat.factorial (2 * Module.finrank ℤ E.toAffine.Point + 2) : ℝ))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hConv, L', hL'mer, hL'agree⟩ := h E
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
  have hlim := auxConv (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have heqR : ((n : ℝ) + 1) * (Nat.factorial n : ℝ) *
        (Nat.factorial (n + 1) : ℝ) /
        (Nat.factorial (2 * n + 2) : ℝ) =
      ((R : ℝ) + 1) * (Nat.factorial R : ℝ) *
        (Nat.factorial (R + 1) : ℝ) /
        (Nat.factorial (2 * R + 2) : ℝ) :=
    tendsto_nhds_unique hlim hConv
  have hnR : n = R := auxPsiAnti.injective heqR
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
