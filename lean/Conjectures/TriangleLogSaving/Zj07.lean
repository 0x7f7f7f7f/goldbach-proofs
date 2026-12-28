import Mathlib

namespace Conjectures.TriangleLogSaving.Zj07Aux

private noncomputable def g₀ (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t)

private noncomputable def g₀' (t : ℝ) : ℝ := -2 * Real.pi * Real.sin (2 * Real.pi * t)

private noncomputable def f₀ (v : ℝ) : ℝ := (Real.sin (2 * Real.pi * v)) ^ 4

private noncomputable def f₀' (v : ℝ) : ℝ :=
  8 * Real.pi * (Real.sin (2 * Real.pi * v)) ^ 3 * Real.cos (2 * Real.pi * v)

private noncomputable def IB (u y : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, Real.exp ((u / 2) * g₀ y * g₀ v) * g₀ v

private noncomputable def B₀ (u : ℝ) : ℝ :=
  4 * u ^ 2 * ∫ y in (0:ℝ)..1, (g₀' y) ^ 2 * (IB u y) ^ 2

private noncomputable def T₁ (u : ℝ) : ℝ :=
  4 * u ^ 2 * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2

private lemma continuous_g₀ : Continuous g₀ := by
  unfold g₀; continuity

private lemma continuous_g₀' : Continuous g₀' := by
  unfold g₀'; continuity

private lemma continuous_f₀ : Continuous f₀ := by
  unfold f₀; continuity

private lemma continuous_f₀' : Continuous f₀' := by
  unfold f₀'; continuity

private lemma continuous_IB (u : ℝ) : Continuous (IB u) := by
  unfold IB
  have h : Continuous (Function.uncurry fun y v : ℝ => Real.exp ((u / 2) * g₀ y * g₀ v) * g₀ v) := by
    unfold Function.uncurry g₀
    continuity
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1

private lemma hasDerivAt_g₀ (t : ℝ) : HasDerivAt g₀ (g₀' t) t := by
  unfold g₀ g₀'
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  convert h1.cos using 1
  ring

private lemma hasDerivAt_f₀ (v : ℝ) : HasDerivAt f₀ (f₀' v) v := by
  unfold f₀ f₀'
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) v := by
    simpa using (hasDerivAt_id v).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * x))
      (Real.cos (2 * Real.pi * v) * (2 * Real.pi)) v := h1.sin
  convert h2.pow 4 using 1
  ring

private lemma integral_Icc_zero_one (F : ℝ → ℝ) :
    ∫ x in Set.Icc (0:ℝ) 1, F x = ∫ x in (0:ℝ)..1, F x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

private lemma pow_div_fact_le_exp (m : ℕ) :
    ∀ x : ℝ, 0 ≤ x → x ^ m / (m.factorial : ℝ) ≤ Real.exp x := by
  induction m with
  | zero =>
    intro x hx
    simpa using Real.one_le_exp hx
  | succ m ih =>
    intro x hx
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) x,
        HasDerivAt (fun s => Real.exp s - s ^ (m + 1) / ((m + 1).factorial : ℝ))
          (Real.exp t - t ^ m / (m.factorial : ℝ)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have h2 := h1.div_const ((m + 1).factorial : ℝ)
      convert (Real.hasDerivAt_exp t).sub h2 using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hm]
    have hcont : Continuous (fun t => Real.exp t - t ^ m / (m.factorial : ℝ)) := by continuity
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
    have hnn : 0 ≤ ∫ t in (0:ℝ)..x, (Real.exp t - t ^ m / (m.factorial : ℝ)) :=
      intervalIntegral.integral_nonneg hx (fun t ht => sub_nonneg.mpr (ih t ht.1))
    rw [hint] at hnn
    simp only [Real.exp_zero, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero] at hnn
    linarith

private lemma integral_subinterval_le {F : ℝ → ℝ} {a b c d : ℝ}
    (hF : Continuous F) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ F x) :
    ∫ x in c..d, F x ≤ ∫ x in a..b, F x := by
  have h1 : (∫ x in a..c, F x) + (∫ x in c..d, F x) = ∫ x in a..d, F x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable a c) (hF.intervalIntegrable c d)
  have h2 : (∫ x in a..d, F x) + (∫ x in d..b, F x) = ∫ x in a..b, F x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable a d) (hF.intervalIntegrable d b)
  have hnn1 : 0 ≤ ∫ x in a..c, F x :=
    intervalIntegral.integral_nonneg hac (fun x hx => hnn x ⟨hx.1, le_trans hx.2 (le_trans hcd hdb)⟩)
  have hnn2 : 0 ≤ ∫ x in d..b, F x :=
    intervalIntegral.integral_nonneg hdb (fun x hx => hnn x ⟨le_trans (le_trans hac hcd) hx.1, hx.2⟩)
  linarith

private lemma integral_pow_mul_exp_neg_mul_sq_le {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (k : ℕ) :
    ∫ t in (0:ℝ)..L, t ^ (2 * k) * Real.exp (-a * t ^ 2) ≤
      (1 + ((k + 1).factorial : ℝ)) * (1 / Real.sqrt a) ^ (2 * k + 1) := by
  set δ := 1 / Real.sqrt a
  set M := max L δ
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hδ : 0 < δ := by positivity
  have hLM : L ≤ M := le_max_left L δ
  have hδM : δ ≤ M := le_max_right L δ
  have hFcont : Continuous (fun t : ℝ => t ^ (2 * k) * Real.exp (-a * t ^ 2)) := by continuity
  have hleM : ∫ t in (0:ℝ)..L, t ^ (2 * k) * Real.exp (-a * t ^ 2) ≤
      ∫ t in (0:ℝ)..M, t ^ (2 * k) * Real.exp (-a * t ^ 2) :=
    integral_subinterval_le hFcont (le_refl 0) hL hLM
      (fun t ht => mul_nonneg (pow_nonneg ht.1 _) (le_of_lt (Real.exp_pos _)))
  have hsplit : (∫ t in (0:ℝ)..δ, t ^ (2 * k) * Real.exp (-a * t ^ 2)) +
      (∫ t in δ..M, t ^ (2 * k) * Real.exp (-a * t ^ 2)) =
      ∫ t in (0:ℝ)..M, t ^ (2 * k) * Real.exp (-a * t ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hFcont.intervalIntegrable 0 δ) (hFcont.intervalIntegrable δ M)
  have hpart1 : ∫ t in (0:ℝ)..δ, t ^ (2 * k) * Real.exp (-a * t ^ 2) ≤ δ ^ (2 * k + 1) := by
    have hmono : ∫ t in (0:ℝ)..δ, t ^ (2 * k) * Real.exp (-a * t ^ 2) ≤
        ∫ _ in (0:ℝ)..δ, δ ^ (2 * k) := by
      apply intervalIntegral.integral_mono_on (le_of_lt hδ)
        (hFcont.intervalIntegrable 0 δ) intervalIntegrable_const
      intro t ht
      have hexp : Real.exp (-a * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpow : t ^ (2 * k) ≤ δ ^ (2 * k) := pow_le_pow_left₀ ht.1 ht.2 (2 * k)
      calc t ^ (2 * k) * Real.exp (-a * t ^ 2)
          ≤ t ^ (2 * k) * 1 := mul_le_mul_of_nonneg_left hexp (pow_nonneg ht.1 _)
        _ = t ^ (2 * k) := mul_one _
        _ ≤ δ ^ (2 * k) := hpow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    calc ∫ t in (0:ℝ)..δ, t ^ (2 * k) * Real.exp (-a * t ^ 2)
        ≤ (δ - 0) * δ ^ (2 * k) := hmono
      _ = δ ^ (2 * k + 1) := by ring
  have hpart2 : ∫ t in δ..M, t ^ (2 * k) * Real.exp (-a * t ^ 2) ≤
      ((k + 1).factorial : ℝ) * δ ^ (2 * k + 1) := by
    set C := ((k + 1).factorial : ℝ) / a ^ (k + 1)
    have hinv_int : IntervalIntegrable (fun t : ℝ => C * (t ^ 2)⁻¹) MeasureTheory.volume δ M := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hδM] at ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ ht.1)
      exact (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0))).continuousWithinAt
    have hmono : ∫ t in δ..M, t ^ (2 * k) * Real.exp (-a * t ^ 2) ≤
        ∫ t in δ..M, C * (t ^ 2)⁻¹ := by
      apply intervalIntegral.integral_mono_on hδM (hFcont.intervalIntegrable δ M) hinv_int
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hδ ht.1
      have hfact : (a * t ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (a * t ^ 2) :=
        pow_div_fact_le_exp (k + 1) (a * t ^ 2) (by positivity)
      have hfact_pos : (0 : ℝ) < (a * t ^ 2) ^ (k + 1) := by positivity
      have hexp_bound : Real.exp (-a * t ^ 2) ≤
          ((k + 1).factorial : ℝ) / (a * t ^ 2) ^ (k + 1) := by
        rw [show -a * t ^ 2 = -(a * t ^ 2) by ring, Real.exp_neg]
        rw [le_div_iff₀ hfact_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
        have hfpos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
        rw [div_le_iff₀ hfpos] at hfact
        linarith
      calc t ^ (2 * k) * Real.exp (-a * t ^ 2)
          ≤ t ^ (2 * k) * (((k + 1).factorial : ℝ) / (a * t ^ 2) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ = C * (t ^ 2)⁻¹ := by
            dsimp only [C]
            rw [mul_pow, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
            have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt htpos)
            have ht2k : t ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) (ne_of_gt htpos)
            have ha1 : a ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (ne_of_gt ha)
            field_simp [ht2, ht2k, ha1]
            exact (pow_add t (2 * k) 2).symm
    have hftc : ∫ t in δ..M, (t ^ 2)⁻¹ = δ⁻¹ - M⁻¹ := by
      have hderiv : ∀ t ∈ Set.uIcc δ M, HasDerivAt (fun s : ℝ => -s⁻¹) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le hδM] at ht
        have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ ht.1)
        have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht0).neg
        rwa [neg_neg] at h1
      have hint2 : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) MeasureTheory.volume δ M := by
        apply ContinuousOn.intervalIntegrable
        intro t ht
        rw [Set.uIcc_of_le hδM] at ht
        have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ ht.1)
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).continuousWithinAt
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2
      linarith
    have hMpos : 0 < M := lt_of_lt_of_le hδ hδM
    have hCeq : C * δ⁻¹ = ((k + 1).factorial : ℝ) * δ ^ (2 * k + 1) := by
      dsimp only [C, δ]
      have hs0 : Real.sqrt a ≠ 0 := ne_of_gt hsq
      have ha_pow : a ^ (k + 1) = (Real.sqrt a) ^ (2 * k + 2) := by
        rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, Real.sq_sqrt (le_of_lt ha)]
      rw [ha_pow, one_div, inv_inv, inv_pow, show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ]
      field_simp [hs0]
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    have hCnn : 0 ≤ C := by positivity
    calc ∫ t in δ..M, t ^ (2 * k) * Real.exp (-a * t ^ 2)
        ≤ C * (δ⁻¹ - M⁻¹) := hmono
      _ ≤ C * δ⁻¹ := mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hMpos]) hCnn
      _ = ((k + 1).factorial : ℝ) * δ ^ (2 * k + 1) := hCeq
  linarith

private lemma integral_zero_one_quarter_fold (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ t in (0:ℝ)..1, F t =
      ∫ s in (0:ℝ)..(1/4 : ℝ), (F s + F (1/2 - s) + F (1/2 + s) + F (1 - s)) := by
  have h12 : (∫ t in (0:ℝ)..(1/4 : ℝ), F t) + (∫ t in (1/4 : ℝ)..(1/2 : ℝ), F t) =
      ∫ t in (0:ℝ)..(1/2 : ℝ), F t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 (1/4)) (hF.intervalIntegrable (1/4) (1/2))
  have h34 : (∫ t in (1/2 : ℝ)..(3/4 : ℝ), F t) + (∫ t in (3/4 : ℝ)..1, F t) =
      ∫ t in (1/2 : ℝ)..1, F t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (1/2) (3/4)) (hF.intervalIntegrable (3/4) 1)
  have h01 : (∫ t in (0:ℝ)..(1/2 : ℝ), F t) + (∫ t in (1/2 : ℝ)..1, F t) =
      ∫ t in (0:ℝ)..1, F t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 (1/2)) (hF.intervalIntegrable (1/2) 1)
  have hq2 : ∫ t in (1/4 : ℝ)..(1/2 : ℝ), F t = ∫ s in (0:ℝ)..(1/4 : ℝ), F (1/2 - s) := by
    rw [intervalIntegral.integral_comp_sub_left]; norm_num
  have hq3 : ∫ t in (1/2 : ℝ)..(3/4 : ℝ), F t = ∫ s in (0:ℝ)..(1/4 : ℝ), F (1/2 + s) := by
    rw [intervalIntegral.integral_comp_add_left]; norm_num
  have hq4 : ∫ t in (3/4 : ℝ)..1, F t = ∫ s in (0:ℝ)..(1/4 : ℝ), F (1 - s) := by
    rw [intervalIntegral.integral_comp_sub_left]; norm_num
  have hi1 : IntervalIntegrable (fun s => F s) MeasureTheory.volume 0 (1/4) :=
    hF.intervalIntegrable 0 (1/4)
  have hi2 : IntervalIntegrable (fun s => F (1/2 - s)) MeasureTheory.volume 0 (1/4) :=
    (hF.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (1/4)
  have hi3 : IntervalIntegrable (fun s => F (1/2 + s)) MeasureTheory.volume 0 (1/4) :=
    (hF.comp (continuous_const.add continuous_id)).intervalIntegrable 0 (1/4)
  have hi4 : IntervalIntegrable (fun s => F (1 - s)) MeasureTheory.volume 0 (1/4) :=
    (hF.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (1/4)
  rw [← h01, ← h12, ← h34, hq2, hq3, hq4]
  rw [intervalIntegral.integral_add (hi1.add hi2 |>.add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2]
  ring

private lemma integral_zero_one_quarter_symm (F : ℝ → ℝ) (hF : Continuous F)
    (h2 : ∀ s, F (1/2 - s) = F s) (h3 : ∀ s, F (1/2 + s) = F s) (h4 : ∀ s, F (1 - s) = F s) :
    ∫ t in (0:ℝ)..1, F t = 4 * ∫ s in (0:ℝ)..(1/4 : ℝ), F s := by
  rw [integral_zero_one_quarter_fold F hF]
  have hsimp : (fun s => F s + F (1/2 - s) + F (1/2 + s) + F (1 - s)) = fun s => 4 * F s := by
    ext s
    rw [h2 s, h3 s, h4 s]
    ring
  rw [hsimp, intervalIntegral.integral_const_mul]

private lemma g₀_half_sub (s : ℝ) : g₀ (1/2 - s) = -g₀ s := by
  unfold g₀
  rw [show 2 * Real.pi * (1/2 - s) = Real.pi - 2 * Real.pi * s by ring, Real.cos_pi_sub]

private lemma g₀_half_add (s : ℝ) : g₀ (1/2 + s) = -g₀ s := by
  unfold g₀
  rw [show 2 * Real.pi * (1/2 + s) = 2 * Real.pi * s + Real.pi by ring, Real.cos_add_pi]

private lemma g₀_one_sub (s : ℝ) : g₀ (1 - s) = g₀ s := by
  unfold g₀
  rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.cos_two_pi_sub]

private lemma g₀'_half_sub (s : ℝ) : g₀' (1/2 - s) = g₀' s := by
  unfold g₀'
  rw [show 2 * Real.pi * (1/2 - s) = Real.pi - 2 * Real.pi * s by ring, Real.sin_pi_sub]

private lemma g₀'_half_add (s : ℝ) : g₀' (1/2 + s) = -g₀' s := by
  unfold g₀'
  rw [show 2 * Real.pi * (1/2 + s) = 2 * Real.pi * s + Real.pi by ring, Real.sin_add_pi]
  ring

private lemma g₀'_one_sub (s : ℝ) : g₀' (1 - s) = -g₀' s := by
  unfold g₀'
  rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.sin_two_pi_sub]
  ring

private lemma f₀'_sq_half_sub (s : ℝ) : (f₀' (1/2 - s)) ^ 2 = (f₀' s) ^ 2 := by
  unfold f₀'
  rw [show 2 * Real.pi * (1/2 - s) = Real.pi - 2 * Real.pi * s by ring,
    Real.sin_pi_sub, Real.cos_pi_sub]
  ring

private lemma f₀'_sq_half_add (s : ℝ) : (f₀' (1/2 + s)) ^ 2 = (f₀' s) ^ 2 := by
  unfold f₀'
  rw [show 2 * Real.pi * (1/2 + s) = 2 * Real.pi * s + Real.pi by ring,
    Real.sin_add_pi, Real.cos_add_pi]
  ring

private lemma f₀'_sq_one_sub (s : ℝ) : (f₀' (1 - s)) ^ 2 = (f₀' s) ^ 2 := by
  unfold f₀'
  rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring,
    Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  ring

private lemma sin_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) x, HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t := by
    intro t _
    exact (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
  have hcont : Continuous (fun t => 1 - Real.cos t) := by continuity
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0:ℝ)..x, (1 - Real.cos t) :=
    intervalIntegral.integral_nonneg hx (fun t _ => sub_nonneg.mpr (Real.cos_le_one t))
  rw [hint] at hnn
  simp only [Real.sin_zero, sub_zero] at hnn
  linarith

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) y,
        HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert (hasDerivAt_const t (1:ℝ)).sub (hsq.div_const 2) using 1
        ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1
      ring
    have hcont : Continuous (fun t => t - Real.sin t) := by continuity
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0:ℝ)..y, (t - Real.sin t) :=
      intervalIntegral.integral_nonneg hy (fun t ht => sub_nonneg.mpr (sin_le_of_nonneg ht.1))
    rw [hint] at hnn
    norm_num [Real.cos_zero] at hnn
    linarith
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (by linarith)
    rw [Real.cos_neg, neg_sq] at h
    exact h

private lemma g₀_ge (t : ℝ) : 1 - 2 * Real.pi ^ 2 * t ^ 2 ≤ g₀ t := by
  unfold g₀
  have h := one_sub_sq_div_two_le_cos (2 * Real.pi * t)
  linarith

private lemma g₀_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/4) : 0 ≤ g₀ t := by
  unfold g₀
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

private lemma four_mul_le_sin_two_pi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/4) :
    4 * t ≤ Real.sin (2 * Real.pi * t) := by
  have h := Real.mul_le_sin (x := 2 * Real.pi * t) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have heq : 2 / Real.pi * (2 * Real.pi * t) = 4 * t := by field_simp [hpi]; ring
  linarith

private lemma g₀_le_one_sub_eight_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/4) :
    g₀ t ≤ 1 - 8 * t ^ 2 := by
  unfold g₀
  have hsin : 2 * t ≤ Real.sin (Real.pi * t) := by
    have h := Real.mul_le_sin (x := Real.pi * t) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have heq : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [hpi]
    linarith
  have hsq : 4 * t ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by nlinarith
  have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * (Real.sin (Real.pi * t)) ^ 2 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (Real.pi * t)
    linarith
  linarith

private lemma g₀_mul_le {y v : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1/4) (hv0 : 0 ≤ v) (hv1 : v ≤ 1/4) :
    g₀ y * g₀ v ≤ 1 - 4 * y ^ 2 - 4 * v ^ 2 := by
  have hgy0 : 0 ≤ g₀ y := g₀_nonneg hy0 hy1
  have hgv0 : 0 ≤ g₀ v := g₀_nonneg hv0 hv1
  have hgy1 : g₀ y ≤ 1 - 8 * y ^ 2 := g₀_le_one_sub_eight_sq hy0 hy1
  have hgv1 : g₀ v ≤ 1 - 8 * v ^ 2 := g₀_le_one_sub_eight_sq hv0 hv1
  have hprod : g₀ y * g₀ v ≤ (1 - 8 * y ^ 2) * (1 - 8 * v ^ 2) :=
    mul_le_mul hgy1 hgv1 hgv0 (by nlinarith)
  have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
  have hv2 : v ^ 2 ≤ 1 / 16 := by nlinarith
  have hcross : 64 * y ^ 2 * v ^ 2 ≤ 4 * y ^ 2 + 4 * v ^ 2 := by nlinarith
  nlinarith

private lemma sum_neg_one_pow_Icc_even {n : ℕ} (hn : Even n) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ j = 0 := by
  rcases hn with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1 + (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (m + m))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [ih]
    have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num
    linarith

private lemma integral_cos_two_pi_mul_nat (k : ℕ) (hk : 0 < k) :
    ∫ t in (0:ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t) = 0 := by
  have hk0 : (2 * (k : ℝ) * Real.pi) ≠ 0 := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun s => Real.sin (2 * (k : ℝ) * Real.pi * s) / (2 * (k : ℝ) * Real.pi))
        (Real.cos (2 * (k : ℝ) * Real.pi * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 2 * (k : ℝ) * Real.pi * s) (2 * (k : ℝ) * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (k : ℝ) * Real.pi)
    convert h1.sin.div_const (2 * (k : ℝ) * Real.pi) using 1
    field_simp [hk0]
  have hcont : Continuous (fun t : ℝ => Real.cos (2 * (k : ℝ) * Real.pi * t)) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have hsin1 : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  rw [mul_one, mul_zero, hsin1, Real.sin_zero]
  ring

private lemma integral_g₀_eq_zero : ∫ v in (0:ℝ)..1, g₀ v = 0 := by
  have h := integral_cos_two_pi_mul_nat 1 Nat.zero_lt_one
  have heq : (fun v : ℝ => g₀ v) = fun v => Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi * v) := by
    ext v; unfold g₀; push_cast; ring_nf
  rw [heq]
  exact h

private lemma integral_g₀_sq : ∫ t in (0:ℝ)..1, (g₀ t) ^ 2 = 1 / 2 := by
  have hrew : (fun t => (g₀ t) ^ 2) = fun t => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * (2 : ℕ) * Real.pi * t) := by
    ext t
    unfold g₀
    rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi * t = 2 * (2 * Real.pi * t) by push_cast; ring,
      Real.cos_two_mul]
    ring
  rw [hrew, intervalIntegral.integral_add intervalIntegrable_const
    ((by continuity : Continuous fun t => (1 / 2 : ℝ) * Real.cos (2 * (2 : ℕ) * Real.pi * t)).intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_mul_nat 2 (by norm_num)]
  norm_num

private lemma integral_sin_two_pi_sq : ∫ t in (0:ℝ)..1, (Real.sin (2 * Real.pi * t)) ^ 2 = 1 / 2 := by
  have hrew : (fun t => (Real.sin (2 * Real.pi * t)) ^ 2) = fun t => 1 - (g₀ t) ^ 2 := by
    ext t
    unfold g₀
    linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  have hg2 : IntervalIntegrable (fun t => (g₀ t) ^ 2) MeasureTheory.volume 0 1 := by
    unfold g₀; exact (by continuity : Continuous _).intervalIntegrable 0 1
  rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const hg2]
  rw [intervalIntegral.integral_const, integral_g₀_sq]
  norm_num

private lemma integral_g₀'_sq : ∫ t in (0:ℝ)..1, (g₀' t) ^ 2 = 2 * Real.pi ^ 2 := by
  have hrew : (fun t => (g₀' t) ^ 2) = fun t => (4 * Real.pi ^ 2) * (Real.sin (2 * Real.pi * t)) ^ 2 := by
    ext t; unfold g₀'; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sin_two_pi_sq]
  ring

private lemma integral_f₀'_sq : ∫ v in (0:ℝ)..1, (f₀' v) ^ 2 = (5 / 2) * Real.pi ^ 2 := by
  have hid : ∀ θ : ℝ,
      (Real.sin θ) ^ 6 * (Real.cos θ) ^ 2 =
        (5 / 128 : ℝ) - (1 / 32) * Real.cos (2 * θ) - (1 / 32) * Real.cos (4 * θ) +
          (1 / 32) * Real.cos (6 * θ) - (1 / 128) * Real.cos (8 * θ) := by
    intro θ
    have hc : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hc2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
      rw [Real.cos_two_mul, hc]; ring
    have hc4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    have hc6 : Real.cos (6 * θ) = 4 * (Real.cos (2 * θ)) ^ 3 - 3 * Real.cos (2 * θ) := by
      rw [show 6 * θ = 4 * θ + 2 * θ by ring, Real.cos_add,
        show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.sin_two_mul]
      have hs2 : (Real.sin (2 * θ)) ^ 2 = 1 - (Real.cos (2 * θ)) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (2 * θ)]
      calc (2 * Real.cos (2 * θ) ^ 2 - 1) * Real.cos (2 * θ) -
            2 * Real.sin (2 * θ) * Real.cos (2 * θ) * Real.sin (2 * θ)
          = (2 * Real.cos (2 * θ) ^ 2 - 1) * Real.cos (2 * θ) -
            2 * Real.cos (2 * θ) * (Real.sin (2 * θ)) ^ 2 := by ring
        _ = (2 * Real.cos (2 * θ) ^ 2 - 1) * Real.cos (2 * θ) -
            2 * Real.cos (2 * θ) * (1 - Real.cos (2 * θ) ^ 2) := by rw [hs2]
        _ = 4 * Real.cos (2 * θ) ^ 3 - 3 * Real.cos (2 * θ) := by ring
    have hc8 : Real.cos (8 * θ) = 2 * (Real.cos (4 * θ)) ^ 2 - 1 := by
      rw [show 8 * θ = 2 * (4 * θ) by ring, Real.cos_two_mul]
    rw [hc, hc8, hc6, hc4, hc2]
    ring
  have hrew : (fun v => (f₀' v) ^ 2) = fun v =>
      (64 * Real.pi ^ 2) *
        ((5 / 128 : ℝ)
          + (-1 / 32 : ℝ) * Real.cos (2 * (2 : ℕ) * Real.pi * v)
          + (-1 / 32 : ℝ) * Real.cos (2 * (4 : ℕ) * Real.pi * v)
          + (1 / 32 : ℝ) * Real.cos (2 * (6 : ℕ) * Real.pi * v)
          + (-1 / 128 : ℝ) * Real.cos (2 * (8 : ℕ) * Real.pi * v)) := by
    ext v
    unfold f₀'
    have h := hid (2 * Real.pi * v)
    have h2 : 2 * ((2 : ℕ) : ℝ) * Real.pi * v = 2 * (2 * Real.pi * v) := by push_cast; ring
    have h4 : 2 * ((4 : ℕ) : ℝ) * Real.pi * v = 4 * (2 * Real.pi * v) := by push_cast; ring
    have h6 : 2 * ((6 : ℕ) : ℝ) * Real.pi * v = 6 * (2 * Real.pi * v) := by push_cast; ring
    have h8 : 2 * ((8 : ℕ) : ℝ) * Real.pi * v = 8 * (2 * Real.pi * v) := by push_cast; ring
    rw [h2, h4, h6, h8]
    calc (8 * Real.pi * Real.sin (2 * Real.pi * v) ^ 3 * Real.cos (2 * Real.pi * v)) ^ 2
        = 64 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * v) ^ 6 * Real.cos (2 * Real.pi * v) ^ 2) := by ring
      _ = 64 * Real.pi ^ 2 * _ := by rw [h]; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have ic0 : IntervalIntegrable (fun _ : ℝ => (5 / 128 : ℝ)) MeasureTheory.volume 0 1 := intervalIntegrable_const
  have ic2 : IntervalIntegrable (fun v => (-1 / 32 : ℝ) * Real.cos (2 * (2 : ℕ) * Real.pi * v)) MeasureTheory.volume 0 1 :=
    (by continuity : Continuous _).intervalIntegrable 0 1
  have ic4 : IntervalIntegrable (fun v => (-1 / 32 : ℝ) * Real.cos (2 * (4 : ℕ) * Real.pi * v)) MeasureTheory.volume 0 1 :=
    (by continuity : Continuous _).intervalIntegrable 0 1
  have ic6 : IntervalIntegrable (fun v => (1 / 32 : ℝ) * Real.cos (2 * (6 : ℕ) * Real.pi * v)) MeasureTheory.volume 0 1 :=
    (by continuity : Continuous _).intervalIntegrable 0 1
  have ic8 : IntervalIntegrable (fun v => (-1 / 128 : ℝ) * Real.cos (2 * (8 : ℕ) * Real.pi * v)) MeasureTheory.volume 0 1 :=
    (by continuity : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (ic0.add ic2 |>.add ic4 |>.add ic6) ic8,
    intervalIntegral.integral_add (ic0.add ic2 |>.add ic4) ic6,
    intervalIntegral.integral_add (ic0.add ic2) ic4,
    intervalIntegral.integral_add ic0 ic2]
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_nat 2 (by norm_num),
    intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_nat 4 (by norm_num),
    intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_nat 6 (by norm_num),
    intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_nat 8 (by norm_num)]
  norm_num
  ring

private lemma IB_quarter_fold (u y : ℝ) :
    IB u y = 2 * ∫ s in (0:ℝ)..(1/4 : ℝ),
      (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s := by
  unfold IB
  have hcont : Continuous (fun v => Real.exp ((u / 2) * g₀ y * g₀ v) * g₀ v) := by
    have := continuous_g₀; fun_prop
  rw [integral_zero_one_quarter_fold _ hcont]
  have hsimp : (fun s =>
      Real.exp ((u / 2) * g₀ y * g₀ s) * g₀ s +
      Real.exp ((u / 2) * g₀ y * g₀ (1/2 - s)) * g₀ (1/2 - s) +
      Real.exp ((u / 2) * g₀ y * g₀ (1/2 + s)) * g₀ (1/2 + s) +
      Real.exp ((u / 2) * g₀ y * g₀ (1 - s)) * g₀ (1 - s)) =
      fun s => 2 * ((Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s) := by
    ext s
    rw [g₀_half_sub, g₀_half_add, g₀_one_sub]
    have hneg : (u / 2) * g₀ y * (-g₀ s) = -((u / 2) * g₀ y * g₀ s) := by ring
    rw [hneg]
    ring
  rw [hsimp, intervalIntegral.integral_const_mul]

private lemma IB_half_sub (u s : ℝ) : IB u (1/2 - s) = -IB u s := by
  rw [IB_quarter_fold, IB_quarter_fold, g₀_half_sub]
  have hsimp : (fun t => (Real.exp ((u / 2) * (-g₀ s) * g₀ t) - Real.exp (-(u / 2) * (-g₀ s) * g₀ t)) * g₀ t) =
      fun t => -((Real.exp ((u / 2) * g₀ s * g₀ t) - Real.exp (-(u / 2) * g₀ s * g₀ t)) * g₀ t) := by
    ext t
    rw [show (u / 2) * (-g₀ s) * g₀ t = -(u / 2) * g₀ s * g₀ t by ring,
      show -(u / 2) * (-g₀ s) * g₀ t = (u / 2) * g₀ s * g₀ t by ring]
    ring
  rw [hsimp, intervalIntegral.integral_neg]
  ring

private lemma IB_half_add (u s : ℝ) : IB u (1/2 + s) = -IB u s := by
  rw [IB_quarter_fold, IB_quarter_fold, g₀_half_add]
  have hsimp : (fun t => (Real.exp ((u / 2) * (-g₀ s) * g₀ t) - Real.exp (-(u / 2) * (-g₀ s) * g₀ t)) * g₀ t) =
      fun t => -((Real.exp ((u / 2) * g₀ s * g₀ t) - Real.exp (-(u / 2) * g₀ s * g₀ t)) * g₀ t) := by
    ext t
    rw [show (u / 2) * (-g₀ s) * g₀ t = -(u / 2) * g₀ s * g₀ t by ring,
      show -(u / 2) * (-g₀ s) * g₀ t = (u / 2) * g₀ s * g₀ t by ring]
    ring
  rw [hsimp, intervalIntegral.integral_neg]
  ring

private lemma IB_one_sub (u s : ℝ) : IB u (1 - s) = IB u s := by
  rw [IB_quarter_fold, IB_quarter_fold, g₀_one_sub]

private lemma B₀_quarter_fold (u : ℝ) :
    B₀ u = 16 * u ^ 2 * ∫ y in (0:ℝ)..(1/4 : ℝ), (g₀' y) ^ 2 * (IB u y) ^ 2 := by
  unfold B₀
  have hcont : Continuous (fun y => (g₀' y) ^ 2 * (IB u y) ^ 2) :=
    (continuous_g₀'.pow 2).mul ((continuous_IB u).pow 2)
  rw [integral_zero_one_quarter_symm _ hcont
    (fun s => by rw [g₀'_half_sub, IB_half_sub]; ring)
    (fun s => by rw [g₀'_half_add, IB_half_add]; ring)
    (fun s => by rw [g₀'_one_sub, IB_one_sub]; ring)]
  ring

private lemma B₀_upper {u : ℝ} (hu : 0 < u) :
    B₀ u ≤ 768 * Real.pi ^ 4 * Real.exp u / Real.sqrt u := by
  rw [B₀_quarter_fold]
  have hIB_bound : ∀ y ∈ Set.Icc (0:ℝ) (1/4),
      0 ≤ IB u y ∧ IB u y ≤ (4 / Real.sqrt (2 * u)) * Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2) := by
    intro y hy
    rw [IB_quarter_fold]
    have hcont1 : Continuous (fun s => (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s) := by
      have := continuous_g₀; fun_prop
    have hcont2 : Continuous (fun s => (Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2)) * Real.exp (-2 * u * s ^ 2)) := by
      continuity
    constructor
    · apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro s hs
      have hgy := g₀_nonneg hy.1 hy.2
      have hgs := g₀_nonneg hs.1 hs.2
      have harg : 0 ≤ (u / 2) * g₀ y * g₀ s := by positivity
      have hexp : Real.exp (-(u / 2) * g₀ y * g₀ s) ≤ Real.exp ((u / 2) * g₀ y * g₀ s) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg (sub_nonneg.mpr hexp) hgs
    · have hmono : ∫ s in (0:ℝ)..(1/4 : ℝ),
          (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s ≤
          ∫ s in (0:ℝ)..(1/4 : ℝ),
            (Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2)) * Real.exp (-2 * u * s ^ 2) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (hcont1.intervalIntegrable 0 (1/4)) (hcont2.intervalIntegrable 0 (1/4))
        intro s hs
        have hgs0 := g₀_nonneg hs.1 hs.2
        have hgs1 : g₀ s ≤ 1 := Real.cos_le_one _
        have hmul := g₀_mul_le hy.1 hy.2 hs.1 hs.2
        have hexp_le : Real.exp ((u / 2) * g₀ y * g₀ s) ≤
            Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2) * Real.exp (-2 * u * s ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hsub : Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s) ≤
            Real.exp ((u / 2) * g₀ y * g₀ s) := by
          linarith [Real.exp_pos (-(u / 2) * g₀ y * g₀ s)]
        calc (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s
            ≤ Real.exp ((u / 2) * g₀ y * g₀ s) * 1 :=
              mul_le_mul hsub hgs1 hgs0 (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((u / 2) * g₀ y * g₀ s) := mul_one _
          _ ≤ Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2) * Real.exp (-2 * u * s ^ 2) := hexp_le
      rw [intervalIntegral.integral_const_mul] at hmono
      have hgauss := integral_pow_mul_exp_neg_mul_sq_le (a := 2 * u) (L := 1/4) (by positivity) (by norm_num) 0
      simp only [Nat.mul_zero, pow_zero, one_mul, zero_add, Nat.factorial_one, Nat.cast_one, pow_one] at hgauss
      have hgauss' : ∫ s in (0:ℝ)..(1/4 : ℝ), Real.exp (-2 * u * s ^ 2) ≤ 2 / Real.sqrt (2 * u) := by
        have h1 : (fun s : ℝ => Real.exp (-2 * u * s ^ 2)) = fun s => Real.exp (-(2 * u) * s ^ 2) := by
          ext s; ring_nf
        rw [h1]
        have h2 : (1 + 1 : ℝ) * (1 / Real.sqrt (2 * u)) = 2 / Real.sqrt (2 * u) := by ring
        linarith
      have hconst_nn : 0 ≤ Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2) := by positivity
      calc 2 * ∫ s in (0:ℝ)..(1/4 : ℝ),
            (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s
          ≤ 2 * ((Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2)) *
              ∫ s in (0:ℝ)..(1/4 : ℝ), Real.exp (-2 * u * s ^ 2)) :=
            mul_le_mul_of_nonneg_left hmono (by norm_num)
        _ ≤ 2 * ((Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2)) * (2 / Real.sqrt (2 * u))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgauss' hconst_nn) (by norm_num)
        _ = (4 / Real.sqrt (2 * u)) * Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2) := by ring
  have houter_cont1 : Continuous (fun y => (g₀' y) ^ 2 * (IB u y) ^ 2) :=
    (continuous_g₀'.pow 2).mul ((continuous_IB u).pow 2)
  have houter_cont2 : Continuous (fun y => ((128 * Real.pi ^ 4 / u) * Real.exp u) * (y ^ 2 * Real.exp (-4 * u * y ^ 2))) := by
    continuity
  have houter_mono : ∫ y in (0:ℝ)..(1/4 : ℝ), (g₀' y) ^ 2 * (IB u y) ^ 2 ≤
      ∫ y in (0:ℝ)..(1/4 : ℝ), ((128 * Real.pi ^ 4 / u) * Real.exp u) * (y ^ 2 * Real.exp (-4 * u * y ^ 2)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (houter_cont1.intervalIntegrable 0 (1/4)) (houter_cont2.intervalIntegrable 0 (1/4))
    intro y hy
    rcases hIB_bound y hy with ⟨hIB0, hIB1⟩
    have hIBsq : (IB u y) ^ 2 ≤ (8 / u) * Real.exp u * Real.exp (-4 * u * y ^ 2) := by
      have hsq1 : (IB u y) ^ 2 ≤ ((4 / Real.sqrt (2 * u)) * Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hIB0 hIB1 2
      have hsq2 : ((4 / Real.sqrt (2 * u)) * Real.exp (u / 2) * Real.exp (-2 * u * y ^ 2)) ^ 2 =
          (8 / u) * Real.exp u * Real.exp (-4 * u * y ^ 2) := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        rw [sq (Real.exp (u / 2)), ← Real.exp_add, show u / 2 + u / 2 = u by ring]
        rw [sq (Real.exp (-2 * u * y ^ 2)), ← Real.exp_add,
          show -2 * u * y ^ 2 + -2 * u * y ^ 2 = -4 * u * y ^ 2 by ring]
        have hu0 : u ≠ 0 := ne_of_gt hu
        field_simp [hu0]
        ring
      linarith
    have hg'sq : (g₀' y) ^ 2 ≤ 16 * Real.pi ^ 4 * y ^ 2 := by
      unfold g₀'
      have hsin : |Real.sin (2 * Real.pi * y)| ≤ |2 * Real.pi * y| := Real.abs_sin_le_abs
      have hsin2 : (Real.sin (2 * Real.pi * y)) ^ 2 ≤ (2 * Real.pi * y) ^ 2 := by
        rw [← sq_abs (Real.sin (2 * Real.pi * y)), ← sq_abs (2 * Real.pi * y)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      calc (-2 * Real.pi * Real.sin (2 * Real.pi * y)) ^ 2
          = 4 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * y)) ^ 2 := by ring
        _ ≤ 4 * Real.pi ^ 2 * (2 * Real.pi * y) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin2 (by positivity)
        _ = 16 * Real.pi ^ 4 * y ^ 2 := by ring
    calc (g₀' y) ^ 2 * (IB u y) ^ 2
        ≤ (16 * Real.pi ^ 4 * y ^ 2) * ((8 / u) * Real.exp u * Real.exp (-4 * u * y ^ 2)) :=
          mul_le_mul hg'sq hIBsq (sq_nonneg _) (by positivity)
      _ = ((128 * Real.pi ^ 4 / u) * Real.exp u) * (y ^ 2 * Real.exp (-4 * u * y ^ 2)) := by ring
  rw [intervalIntegral.integral_const_mul] at houter_mono
  have hgauss2 := integral_pow_mul_exp_neg_mul_sq_le (a := 4 * u) (L := 1/4) (by positivity) (by norm_num) 1
  have hgauss2' : ∫ y in (0:ℝ)..(1/4 : ℝ), y ^ 2 * Real.exp (-4 * u * y ^ 2) ≤
      3 / (8 * u * Real.sqrt u) := by
    have h4u : Real.sqrt (4 * u) = 2 * Real.sqrt u := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    have hsimp : (1 + ((1 + 1).factorial : ℝ)) * (1 / Real.sqrt (4 * u)) ^ (2 * 1 + 1) =
        3 / (8 * u * Real.sqrt u) := by
      rw [h4u, show Nat.factorial (1 + 1) = 2 by rfl]
      push_cast
      have hsu : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
      have hsu3 : (Real.sqrt u) ^ 3 = u * Real.sqrt u := by rw [pow_succ, hsu]
      have hs0 : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
      have hu0 : u ≠ 0 := ne_of_gt hu
      rw [div_pow, one_pow, mul_pow, hsu3]
      field_simp [hs0, hu0]
      ring
    have heq : (fun y : ℝ => y ^ 2 * Real.exp (-4 * u * y ^ 2)) =
        fun y => y ^ (2 * 1) * Real.exp (-(4 * u) * y ^ 2) := by
      ext y; ring_nf
    rw [heq]
    linarith
  have hpref_nn : 0 ≤ (128 * Real.pi ^ 4 / u) * Real.exp u := by positivity
  calc 16 * u ^ 2 * ∫ y in (0:ℝ)..(1/4 : ℝ), (g₀' y) ^ 2 * (IB u y) ^ 2
      ≤ 16 * u ^ 2 * (((128 * Real.pi ^ 4 / u) * Real.exp u) *
          ∫ y in (0:ℝ)..(1/4 : ℝ), y ^ 2 * Real.exp (-4 * u * y ^ 2)) :=
        mul_le_mul_of_nonneg_left houter_mono (by positivity)
    _ ≤ 16 * u ^ 2 * (((128 * Real.pi ^ 4 / u) * Real.exp u) * (3 / (8 * u * Real.sqrt u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgauss2' hpref_nn) (by positivity)
    _ = 768 * Real.pi ^ 4 * Real.exp u / Real.sqrt u := by
        have hu0 : u ≠ 0 := ne_of_gt hu
        have hs0 : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
        field_simp [hu0, hs0]
        ring

private lemma B₀_lower {u : ℝ} (hu : 100 ≤ u) :
    (Real.pi ^ 2 * Real.exp (-10) / 4) * Real.exp u / Real.sqrt u ≤ B₀ u := by
  rw [B₀_quarter_fold]
  have hupos : 0 < u := by linarith
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hupos
  have hsq_ge : 10 ≤ Real.sqrt u := by
    have h := Real.sqrt_le_sqrt hu
    rwa [show Real.sqrt 100 = 10 by norm_num] at h
  set δ := 1 / (4 * Real.sqrt u)
  have hδpos : 0 < δ := by positivity
  have h2δ_le : 2 * δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [show 2 * (1 / (4 * Real.sqrt u)) = 1 / (2 * Real.sqrt u) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ_le : δ ≤ 1 / 4 := by linarith
  have hpi2_lt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hsq_u : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hupos)
  have hIB_low : ∀ y ∈ Set.Icc δ (2 * δ),
      (Real.exp (-5) / 8) * Real.exp (u / 2) / Real.sqrt u ≤ IB u y := by
    intro y hy
    rw [IB_quarter_fold]
    have hy0 : 0 ≤ y := le_trans (le_of_lt hδpos) hy.1
    have hy1 : y ≤ 1 / 4 := le_trans hy.2 h2δ_le
    have hgy_low : 1 - 8 / u ≤ g₀ y := by
      have h1 := g₀_ge y
      have hy2 : y ^ 2 ≤ 1 / (4 * u) := by
        have h : y ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ hy0 hy.2 2
        have heq : (2 * δ) ^ 2 = 1 / (4 * u) := by
          dsimp only [δ]
          rw [mul_pow, div_pow, one_pow, mul_pow, hsq_u]
          field_simp [ne_of_gt hupos]
          ring
        linarith
      have h2 : 2 * Real.pi ^ 2 * y ^ 2 ≤ 8 / u := by
        calc 2 * Real.pi ^ 2 * y ^ 2
            ≤ 2 * 16 * (1 / (4 * u)) := by
              have h16 : 2 * Real.pi ^ 2 ≤ 32 := by linarith
              have hy2' : 0 ≤ y ^ 2 := sq_nonneg y
              nlinarith
          _ = 8 / u := by ring
      linarith
    have hcont : Continuous (fun s => (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s) := by
      have := continuous_g₀; fun_prop
    have hsub : ∫ s in (0:ℝ)..δ,
        (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s ≤
        ∫ s in (0:ℝ)..(1/4 : ℝ),
        (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s := by
      apply integral_subinterval_le hcont (le_refl 0) (le_of_lt hδpos) hδ_le
      intro s hs
      have hgy := g₀_nonneg hy0 hy1
      have hgs := g₀_nonneg hs.1 hs.2
      have harg : 0 ≤ (u / 2) * g₀ y * g₀ s := by positivity
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) hgs
    have hconst_low : ∫ _ in (0:ℝ)..δ, (Real.exp (-5) / 4) * Real.exp (u / 2) ≤
        ∫ s in (0:ℝ)..δ,
        (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s := by
      apply intervalIntegral.integral_mono_on (le_of_lt hδpos) intervalIntegrable_const
        (hcont.intervalIntegrable 0 δ)
      intro s hs
      have hs2 : s ^ 2 ≤ 1 / (16 * u) := by
        have h : s ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
        have heq : δ ^ 2 = 1 / (16 * u) := by
          dsimp only [δ]
          rw [div_pow, one_pow, mul_pow, hsq_u]
          ring
        linarith
      have hgs_low : 1 - 2 / u ≤ g₀ s := by
        have h1 := g₀_ge s
        have h2 : 2 * Real.pi ^ 2 * s ^ 2 ≤ 2 / u := by
          calc 2 * Real.pi ^ 2 * s ^ 2
              ≤ 32 * (1 / (16 * u)) := by nlinarith [sq_nonneg s]
            _ = 2 / u := by ring
        linarith
      have hgs_half : 1 / 2 ≤ g₀ s := by
        have : 2 / u ≤ 1 / 2 := by rw [div_le_div_iff₀ hupos (by norm_num)]; linarith
        linarith
      have hgy_nn : 0 ≤ 1 - 8 / u := by
        have : 8 / u ≤ 1 := by rw [div_le_one hupos]; linarith
        linarith
      have hgs_nn : 0 ≤ 1 - 2 / u := by
        have : 2 / u ≤ 1 := by rw [div_le_one hupos]; linarith
        linarith
      have hprod : 1 - 10 / u ≤ g₀ y * g₀ s := by
        have hm : (1 - 8 / u) * (1 - 2 / u) ≤ g₀ y * g₀ s :=
          mul_le_mul hgy_low hgs_low hgs_nn (le_trans hgy_nn hgy_low)
        have hexp : (1 - 8 / u) * (1 - 2 / u) = 1 - 10 / u + 16 / u ^ 2 := by ring
        have hpos16 : 0 ≤ 16 / u ^ 2 := by positivity
        linarith
      set z := (u / 2) * g₀ y * g₀ s
      have hz_low : u / 2 - 5 ≤ z := by
        have : (u / 2) * (1 - 10 / u) ≤ (u / 2) * (g₀ y * g₀ s) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        have heq : (u / 2) * (1 - 10 / u) = u / 2 - 5 := by
          field_simp [ne_of_gt hupos]; ring
        dsimp only [z]
        linarith
      have hz_ge1 : 1 ≤ z := by linarith
      have hsinh : (1 / 2) * Real.exp z ≤ Real.exp z - Real.exp (-z) := by
        have h2z : 2 ≤ Real.exp (2 * z) := by
          have := Real.add_one_le_exp (2 * z)
          linarith
        have hmul : 2 * Real.exp (-z) ≤ Real.exp z := by
          have := mul_le_mul_of_nonneg_right h2z (le_of_lt (Real.exp_pos (-z)))
          rw [← Real.exp_add, show 2 * z + -z = z by ring] at this
          linarith
        linarith
      have hexp_z : Real.exp (-5) * Real.exp (u / 2) ≤ Real.exp z := by
        rw [← Real.exp_add, show -5 + u / 2 = u / 2 - 5 by ring]
        exact Real.exp_le_exp.mpr hz_low
      have hneg_eq : -(u / 2) * g₀ y * g₀ s = -z := by dsimp only [z]; ring
      rw [hneg_eq]
      calc (Real.exp (-5) / 4) * Real.exp (u / 2)
          = ((1 / 2) * (Real.exp (-5) * Real.exp (u / 2))) * (1 / 2) := by ring
        _ ≤ ((1 / 2) * Real.exp z) * g₀ s :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_z (by norm_num)) hgs_half (by norm_num) (by positivity)
        _ ≤ (Real.exp z - Real.exp (-z)) * g₀ s :=
            mul_le_mul_of_nonneg_right hsinh (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_low
    calc (Real.exp (-5) / 8) * Real.exp (u / 2) / Real.sqrt u
        = 2 * ((δ - 0) * ((Real.exp (-5) / 4) * Real.exp (u / 2))) := by
          dsimp only [δ]; field_simp [ne_of_gt hsq_pos]; ring
      _ ≤ 2 * ∫ s in (0:ℝ)..δ,
            (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s :=
          mul_le_mul_of_nonneg_left hconst_low (by norm_num)
      _ ≤ 2 * ∫ s in (0:ℝ)..(1/4 : ℝ),
            (Real.exp ((u / 2) * g₀ y * g₀ s) - Real.exp (-(u / 2) * g₀ y * g₀ s)) * g₀ s :=
          mul_le_mul_of_nonneg_left hsub (by norm_num)
  have houter_cont : Continuous (fun y => (g₀' y) ^ 2 * (IB u y) ^ 2) :=
    (continuous_g₀'.pow 2).mul ((continuous_IB u).pow 2)
  have houter_sub : ∫ y in δ..(2 * δ), (g₀' y) ^ 2 * (IB u y) ^ 2 ≤
      ∫ y in (0:ℝ)..(1/4 : ℝ), (g₀' y) ^ 2 * (IB u y) ^ 2 :=
    integral_subinterval_le houter_cont (le_of_lt hδpos) (by linarith) h2δ_le
      (fun y _ => by positivity)
  have houter_low : ∫ _ in δ..(2 * δ), (Real.pi ^ 2 * Real.exp (-10) / 16) * Real.exp u / u ^ 2 ≤
      ∫ y in δ..(2 * δ), (g₀' y) ^ 2 * (IB u y) ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (houter_cont.intervalIntegrable δ (2 * δ))
    intro y hy
    have hy0 : 0 ≤ y := le_trans (le_of_lt hδpos) hy.1
    have hy1 : y ≤ 1 / 4 := le_trans hy.2 h2δ_le
    have hsin : 1 / Real.sqrt u ≤ Real.sin (2 * Real.pi * y) := by
      have h1 := four_mul_le_sin_two_pi hy0 hy1
      have h2 : 1 / Real.sqrt u = 4 * δ := by dsimp only [δ]; ring
      linarith [hy.1]
    have hg'sq : 4 * Real.pi ^ 2 / u ≤ (g₀' y) ^ 2 := by
      unfold g₀'
      have hsin_sq : 1 / u ≤ (Real.sin (2 * Real.pi * y)) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hsin 2
        rwa [div_pow, one_pow, hsq_u] at h
      calc 4 * Real.pi ^ 2 / u = 4 * Real.pi ^ 2 * (1 / u) := by ring
        _ ≤ 4 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * y)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_sq (by positivity)
        _ = (-2 * Real.pi * Real.sin (2 * Real.pi * y)) ^ 2 := by ring
    have hIBsq : (Real.exp (-10) / 64) * Real.exp u / u ≤ (IB u y) ^ 2 := by
      have h1 := hIB_low y hy
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have heq : ((Real.exp (-5) / 8) * Real.exp (u / 2) / Real.sqrt u) ^ 2 =
          (Real.exp (-10) / 64) * Real.exp u / u := by
        rw [div_pow, mul_pow, div_pow, hsq_u]
        rw [sq (Real.exp (-5)), ← Real.exp_add, show (-5 : ℝ) + -5 = -10 by norm_num]
        rw [sq (Real.exp (u / 2)), ← Real.exp_add, show u / 2 + u / 2 = u by ring]
        ring
      linarith
    calc (Real.pi ^ 2 * Real.exp (-10) / 16) * Real.exp u / u ^ 2
        = (4 * Real.pi ^ 2 / u) * ((Real.exp (-10) / 64) * Real.exp u / u) := by ring
      _ ≤ (g₀' y) ^ 2 * (IB u y) ^ 2 :=
          mul_le_mul hg'sq hIBsq (by positivity) (sq_nonneg _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at houter_low
  calc (Real.pi ^ 2 * Real.exp (-10) / 4) * Real.exp u / Real.sqrt u
      = 16 * u ^ 2 * ((2 * δ - δ) * ((Real.pi ^ 2 * Real.exp (-10) / 16) * Real.exp u / u ^ 2)) := by
        dsimp only [δ]
        field_simp [ne_of_gt hupos, ne_of_gt hsq_pos]
        ring
    _ ≤ 16 * u ^ 2 * ∫ y in δ..(2 * δ), (g₀' y) ^ 2 * (IB u y) ^ 2 :=
        mul_le_mul_of_nonneg_left houter_low (by positivity)
    _ ≤ 16 * u ^ 2 * ∫ y in (0:ℝ)..(1/4 : ℝ), (g₀' y) ^ 2 * (IB u y) ^ 2 :=
        mul_le_mul_of_nonneg_left houter_sub (by positivity)

private lemma T₁_upper {u : ℝ} (hu : 0 < u) :
    T₁ u ≤ 51200 * Real.pi ^ 8 * Real.exp u / u ^ 2 := by
  unfold T₁
  have hcont_abs : Continuous (Function.uncurry fun y v : ℝ => Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_abs.comp (continuous_g₀.comp continuous_fst))).mul
        (continuous_abs.comp (continuous_g₀.comp continuous_snd)))).mul
      ((continuous_f₀'.comp continuous_snd).pow 2)
  have hcont_orig : Continuous (Function.uncurry fun y v : ℝ => Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_g₀.comp continuous_fst)).mul
        (continuous_g₀.comp continuous_snd))).mul
      ((continuous_f₀'.comp continuous_snd).pow 2)
  have houter_orig : Continuous (fun y => ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_orig 0 1
  have houter_abs : Continuous (fun y => ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_abs 0 1
  have hle_abs : ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 ≤
      ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (houter_orig.intervalIntegrable 0 1) (houter_abs.intervalIntegrable 0 1)
    intro y _
    have hc1 : Continuous (fun v => Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_g₀)).mul (continuous_f₀'.pow 2)
    have hc2 : Continuous (fun v => Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_g₀))).mul
        (continuous_f₀'.pow 2)
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
    intro v _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hmul : g₀ y * g₀ v ≤ |g₀ y| * |g₀ v| := by
      rw [← abs_mul]; exact le_abs_self _
    have := mul_le_mul_of_nonneg_left hmul (le_of_lt hu)
    linarith
  have hfold_y : ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2 =
      16 * ∫ y in (0:ℝ)..(1/4 : ℝ), ∫ v in (0:ℝ)..(1/4 : ℝ),
        Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 := by
    have hsym2 : ∀ s : ℝ,
        (∫ v in (0:ℝ)..1, Real.exp (u * |g₀ (1/2 - s)| * |g₀ v|) * (f₀' v) ^ 2) =
        ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ s| * |g₀ v|) * (f₀' v) ^ 2 := by
      intro s; apply intervalIntegral.integral_congr; intro v _; rw [g₀_half_sub, abs_neg]
    have hsym3 : ∀ s : ℝ,
        (∫ v in (0:ℝ)..1, Real.exp (u * |g₀ (1/2 + s)| * |g₀ v|) * (f₀' v) ^ 2) =
        ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ s| * |g₀ v|) * (f₀' v) ^ 2 := by
      intro s; apply intervalIntegral.integral_congr; intro v _; rw [g₀_half_add, abs_neg]
    have hsym4 : ∀ s : ℝ,
        (∫ v in (0:ℝ)..1, Real.exp (u * |g₀ (1 - s)| * |g₀ v|) * (f₀' v) ^ 2) =
        ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ s| * |g₀ v|) * (f₀' v) ^ 2 := by
      intro s; apply intervalIntegral.integral_congr; intro v _; rw [g₀_one_sub]
    rw [integral_zero_one_quarter_symm _ houter_abs hsym2 hsym3 hsym4]
    have hinner : ∀ y ∈ Set.Icc (0:ℝ) (1/4),
        ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2 =
        4 * ∫ v in (0:ℝ)..(1/4 : ℝ), Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 := by
      intro y hy
      have hc : Continuous (fun v => Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2) :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_g₀))).mul
          (continuous_f₀'.pow 2)
      rw [integral_zero_one_quarter_symm _ hc
        (fun s => by rw [g₀_half_sub, abs_neg, f₀'_sq_half_sub])
        (fun s => by rw [g₀_half_add, abs_neg, f₀'_sq_half_add])
        (fun s => by rw [g₀_one_sub, f₀'_sq_one_sub])]
      refine congrArg (4 * ·) ?_
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)] at hv
      dsimp only
      rw [abs_of_nonneg (g₀_nonneg hy.1 hy.2), abs_of_nonneg (g₀_nonneg hv.1 hv.2)]
    have heq_int : ∫ y in (0:ℝ)..(1/4 : ℝ), ∫ v in (0:ℝ)..1, Real.exp (u * |g₀ y| * |g₀ v|) * (f₀' v) ^ 2 =
        ∫ y in (0:ℝ)..(1/4 : ℝ), 4 * ∫ v in (0:ℝ)..(1/4 : ℝ), Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)] at hy
      exact hinner y hy
    rw [heq_int, intervalIntegral.integral_const_mul]
    ring
  have houter_q : Continuous (fun y => ∫ v in (0:ℝ)..(1/4 : ℝ), Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_orig 0 (1/4)
  set Iv := ∫ v in (0:ℝ)..(1/4 : ℝ), v ^ 6 * Real.exp (-4 * u * v ^ 2)
  have hbound_q : ∫ y in (0:ℝ)..(1/4 : ℝ), ∫ v in (0:ℝ)..(1/4 : ℝ),
      Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 ≤
      ∫ y in (0:ℝ)..(1/4 : ℝ), (4096 * Real.pi ^ 8 * Real.exp u * Iv) * Real.exp (-4 * u * y ^ 2) := by
    have hcont_rhs_y : Continuous (fun y : ℝ => (4096 * Real.pi ^ 8 * Real.exp u * Iv) * Real.exp (-4 * u * y ^ 2)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
    apply intervalIntegral.integral_mono_on (by norm_num)
      (houter_q.intervalIntegrable 0 (1/4)) (hcont_rhs_y.intervalIntegrable 0 (1/4))
    intro y hy
    have hcont_lhs_v : Continuous (fun v : ℝ => Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_g₀)).mul (continuous_f₀'.pow 2)
    have hcont_rhs_v : Continuous (fun v : ℝ =>
        (4096 * Real.pi ^ 8 * Real.exp u * Real.exp (-4 * u * y ^ 2)) * (v ^ 6 * Real.exp (-4 * u * v ^ 2))) :=
      continuous_const.mul ((continuous_id.pow 6).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))))
    have hinner_le : ∫ v in (0:ℝ)..(1/4 : ℝ), Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 ≤
        ∫ v in (0:ℝ)..(1/4 : ℝ),
          (4096 * Real.pi ^ 8 * Real.exp u * Real.exp (-4 * u * y ^ 2)) * (v ^ 6 * Real.exp (-4 * u * v ^ 2)) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hcont_lhs_v.intervalIntegrable 0 (1/4)) (hcont_rhs_v.intervalIntegrable 0 (1/4))
      intro v hv
      have hexp_le : Real.exp (u * g₀ y * g₀ v) ≤
          Real.exp u * Real.exp (-4 * u * y ^ 2) * Real.exp (-4 * u * v ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmul := g₀_mul_le hy.1 hy.2 hv.1 hv.2
        nlinarith
      have hf'sq : (f₀' v) ^ 2 ≤ 4096 * Real.pi ^ 8 * v ^ 6 := by
        unfold f₀'
        have hsin : |Real.sin (2 * Real.pi * v)| ≤ |2 * Real.pi * v| := Real.abs_sin_le_abs
        have hsin6 : (Real.sin (2 * Real.pi * v)) ^ 6 ≤ (2 * Real.pi * v) ^ 6 := by
          have h2 : (Real.sin (2 * Real.pi * v)) ^ 2 ≤ (2 * Real.pi * v) ^ 2 := by
            rw [← sq_abs (Real.sin (2 * Real.pi * v)), ← sq_abs (2 * Real.pi * v)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
          have h6 := pow_le_pow_left₀ (sq_nonneg _) h2 3
          simpa [← pow_mul] using h6
        have hcos2 : (Real.cos (2 * Real.pi * v)) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * v), sq_nonneg (Real.sin (2 * Real.pi * v))]
        calc (8 * Real.pi * Real.sin (2 * Real.pi * v) ^ 3 * Real.cos (2 * Real.pi * v)) ^ 2
            = 64 * Real.pi ^ 2 * ((Real.sin (2 * Real.pi * v)) ^ 6 * (Real.cos (2 * Real.pi * v)) ^ 2) := by ring
          _ ≤ 64 * Real.pi ^ 2 * ((2 * Real.pi * v) ^ 6 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hsin6 hcos2 (sq_nonneg _) (by positivity)) (by positivity)
          _ = 4096 * Real.pi ^ 8 * v ^ 6 := by ring
      calc Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2
          ≤ (Real.exp u * Real.exp (-4 * u * y ^ 2) * Real.exp (-4 * u * v ^ 2)) *
              (4096 * Real.pi ^ 8 * v ^ 6) :=
            mul_le_mul hexp_le hf'sq (sq_nonneg _) (by positivity)
        _ = (4096 * Real.pi ^ 8 * Real.exp u * Real.exp (-4 * u * y ^ 2)) *
              (v ^ 6 * Real.exp (-4 * u * v ^ 2)) := by ring
    rw [intervalIntegral.integral_const_mul] at hinner_le
    linarith
  rw [intervalIntegral.integral_const_mul] at hbound_q
  have h4u : Real.sqrt (4 * u) = 2 * Real.sqrt u := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hIy : ∫ y in (0:ℝ)..(1/4 : ℝ), Real.exp (-4 * u * y ^ 2) ≤ 1 / Real.sqrt u := by
    have h := integral_pow_mul_exp_neg_mul_sq_le (a := 4 * u) (L := 1/4) (by positivity) (by norm_num) 0
    simp only [Nat.mul_zero, pow_zero, one_mul, zero_add, Nat.factorial_one, Nat.cast_one, pow_one] at h
    rw [h4u] at h
    have heq1 : (fun y : ℝ => Real.exp (-4 * u * y ^ 2)) = fun y => Real.exp (-(4 * u) * y ^ 2) := by
      ext y; ring_nf
    have heq2 : (1 + 1 : ℝ) * (1 / (2 * Real.sqrt u)) = 1 / Real.sqrt u := by
      field_simp [ne_of_gt hsq_pos]; ring
    rw [heq1]
    linarith
  have hIv : Iv ≤ 25 / (128 * u ^ 3 * Real.sqrt u) := by
    dsimp only [Iv]
    have h := integral_pow_mul_exp_neg_mul_sq_le (a := 4 * u) (L := 1/4) (by positivity) (by norm_num) 3
    have hsimp : (1 + ((3 + 1).factorial : ℝ)) * (1 / Real.sqrt (4 * u)) ^ (2 * 3 + 1) =
        25 / (128 * u ^ 3 * Real.sqrt u) := by
      rw [h4u, show Nat.factorial (3 + 1) = 24 by rfl]
      push_cast
      have hsu : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
      have hsu7 : (Real.sqrt u) ^ 7 = u ^ 3 * Real.sqrt u := by
        calc (Real.sqrt u) ^ 7 = ((Real.sqrt u) ^ 2) ^ 3 * Real.sqrt u := by ring
          _ = u ^ 3 * Real.sqrt u := by rw [hsu]
      rw [div_pow, one_pow, mul_pow, hsu7]
      field_simp [ne_of_gt hu, ne_of_gt hsq_pos]
      ring
    have heq1 : (fun v : ℝ => v ^ 6 * Real.exp (-4 * u * v ^ 2)) =
        fun v => v ^ (2 * 3) * Real.exp (-(4 * u) * v ^ 2) := by
      ext v; ring_nf
    rw [heq1]
    linarith
  have hIv_nn : 0 ≤ Iv :=
    intervalIntegral.integral_nonneg (by norm_num) (fun v _ => by positivity)
  have hIy_nn : 0 ≤ ∫ y in (0:ℝ)..(1/4 : ℝ), Real.exp (-4 * u * y ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => by positivity)
  calc 4 * u ^ 2 * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2
      ≤ 4 * u ^ 2 * (16 * ∫ y in (0:ℝ)..(1/4 : ℝ), ∫ v in (0:ℝ)..(1/4 : ℝ),
          Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) := by
        rw [← hfold_y]; exact mul_le_mul_of_nonneg_left hle_abs (by positivity)
    _ ≤ 64 * u ^ 2 * ((4096 * Real.pi ^ 8 * Real.exp u * Iv) *
          ∫ y in (0:ℝ)..(1/4 : ℝ), Real.exp (-4 * u * y ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hbound_q (by positivity : (0:ℝ) ≤ 64 * u ^ 2)
        linarith
    _ ≤ 64 * u ^ 2 * ((4096 * Real.pi ^ 8 * Real.exp u * (25 / (128 * u ^ 3 * Real.sqrt u))) *
          (1 / Real.sqrt u)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul _ hIy hIy_nn (by positivity)
        exact mul_le_mul_of_nonneg_left hIv (by positivity)
    _ = 51200 * Real.pi ^ 8 * Real.exp u / u ^ 2 := by
        have hsu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu)
        have hs0 : Real.sqrt u ≠ 0 := ne_of_gt hsq_pos
        have hu0 : u ≠ 0 := ne_of_gt hu
        calc 64 * u ^ 2 * ((4096 * Real.pi ^ 8 * Real.exp u * (25 / (128 * u ^ 3 * Real.sqrt u))) * (1 / Real.sqrt u))
            = (64 * 4096 * 25 / 128) * Real.pi ^ 8 * Real.exp u * (u ^ 2 / (u ^ 3 * (Real.sqrt u * Real.sqrt u))) := by
              field_simp [hs0, hu0]
          _ = 51200 * Real.pi ^ 8 * Real.exp u * (u ^ 2 / (u ^ 3 * u)) := by rw [hsu]; ring
          _ = 51200 * Real.pi ^ 8 * Real.exp u / u ^ 2 := by field_simp [hu0]

private lemma T₁_lower {u : ℝ} (hu : 100 ≤ u) :
    (4 * Real.pi ^ 2 * Real.exp (-10)) * Real.exp u / u ^ 2 ≤ T₁ u := by
  unfold T₁
  have hupos : 0 < u := by linarith
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hupos
  have hsq_ge : 10 ≤ Real.sqrt u := by
    have h := Real.sqrt_le_sqrt hu
    rwa [show Real.sqrt 100 = 10 by norm_num] at h
  have hsq_u : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hupos)
  set δ := 1 / (4 * Real.sqrt u)
  have hδpos : 0 < δ := by positivity
  have h2δ_le_q : 2 * δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [show 2 * (1 / (4 * Real.sqrt u)) = 1 / (2 * Real.sqrt u) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2δ_le1 : 2 * δ ≤ 1 := by linarith
  have hδ_le1 : δ ≤ 1 := by linarith
  have hpi2_lt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hcont_orig : Continuous (Function.uncurry fun y v : ℝ => Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) := by
    unfold Function.uncurry g₀ f₀'; continuity
  have houter_cont : Continuous (fun y => ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_orig 0 1
  have hinner_low : ∀ y ∈ Set.Icc (0:ℝ) δ,
      δ * (16 * Real.pi ^ 2 * Real.exp (-10) * Real.exp u / u ^ 3) ≤
        ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 := by
    intro y hy
    have hvc : Continuous (fun v => Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) := by
      have := continuous_g₀; have := continuous_f₀'; fun_prop
    have hsub : ∫ v in δ..(2 * δ), Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 ≤
        ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 :=
      integral_subinterval_le hvc (le_of_lt hδpos) (by linarith) h2δ_le1 (fun v _ => by positivity)
    have hgy_low : 1 - 2 / u ≤ g₀ y := by
      have h1 := g₀_ge y
      have hy2 : y ^ 2 ≤ 1 / (16 * u) := by
        have h : y ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
        have heq : δ ^ 2 = 1 / (16 * u) := by dsimp only [δ]; rw [div_pow, one_pow, mul_pow, hsq_u]; ring
        linarith
      have h2 : 2 * Real.pi ^ 2 * y ^ 2 ≤ 2 / u := by
        calc 2 * Real.pi ^ 2 * y ^ 2 ≤ 32 * (1 / (16 * u)) := by nlinarith [sq_nonneg y]
          _ = 2 / u := by ring
      linarith
    have hconst_low : ∫ _ in δ..(2 * δ), (16 * Real.pi ^ 2 * Real.exp (-10) * Real.exp u / u ^ 3) ≤
        ∫ v in δ..(2 * δ), Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hvc.intervalIntegrable δ (2 * δ))
      intro v hv
      have hv0 : 0 ≤ v := le_trans (le_of_lt hδpos) hv.1
      have hv1 : v ≤ 1 / 4 := le_trans hv.2 h2δ_le_q
      have hgv_low : 1 - 8 / u ≤ g₀ v := by
        have h1 := g₀_ge v
        have hv2 : v ^ 2 ≤ 1 / (4 * u) := by
          have h : v ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ hv0 hv.2 2
          have heq : (2 * δ) ^ 2 = 1 / (4 * u) := by
            dsimp only [δ]; rw [mul_pow, div_pow, one_pow, mul_pow, hsq_u]
            field_simp [ne_of_gt hupos]; ring
          linarith
        have h2 : 2 * Real.pi ^ 2 * v ^ 2 ≤ 8 / u := by
          calc 2 * Real.pi ^ 2 * v ^ 2 ≤ 32 * (1 / (4 * u)) := by nlinarith [sq_nonneg v]
            _ = 8 / u := by ring
        linarith
      have hgv_half : 1 / 2 ≤ g₀ v := by
        have : 8 / u ≤ 1 / 2 := by rw [div_le_div_iff₀ hupos (by norm_num)]; linarith
        linarith
      have hgy_nn : 0 ≤ 1 - 2 / u := by
        have : 2 / u ≤ 1 := by rw [div_le_one hupos]; linarith
        linarith
      have hgv_nn : 0 ≤ 1 - 8 / u := by
        have : 8 / u ≤ 1 := by rw [div_le_one hupos]; linarith
        linarith
      have hprod : 1 - 10 / u ≤ g₀ y * g₀ v := by
        have hm := mul_le_mul hgy_low hgv_low hgv_nn (le_trans hgy_nn hgy_low)
        have hexp : (1 - 2 / u) * (1 - 8 / u) = 1 - 10 / u + 16 / u ^ 2 := by ring
        have hpos16 : 0 ≤ 16 / u ^ 2 := by positivity
        linarith
      have hexp_low : Real.exp (-10) * Real.exp u ≤ Real.exp (u * g₀ y * g₀ v) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left hprod (le_of_lt hupos)
        have heq : u * (1 - 10 / u) = -10 + u := by field_simp [ne_of_gt hupos]; ring
        linarith
      have hsin : 1 / Real.sqrt u ≤ Real.sin (2 * Real.pi * v) := by
        have h1 := four_mul_le_sin_two_pi hv0 hv1
        have h2 : 1 / Real.sqrt u = 4 * δ := by dsimp only [δ]; ring
        linarith [hv.1]
      have hf'_low : 4 * Real.pi / (u * Real.sqrt u) ≤ f₀' v := by
        unfold f₀'
        have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * v) := le_trans (by positivity) hsin
        have hsin3 : 1 / (u * Real.sqrt u) ≤ (Real.sin (2 * Real.pi * v)) ^ 3 := by
          have h := pow_le_pow_left₀ (by positivity) hsin 3
          have heq : (1 / Real.sqrt u) ^ 3 = 1 / (u * Real.sqrt u) := by
            rw [div_pow, one_pow, pow_succ, hsq_u]
          linarith
        have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * v) := hgv_half
        calc 4 * Real.pi / (u * Real.sqrt u)
            = (8 * Real.pi * (1 / (u * Real.sqrt u))) * (1 / 2) := by ring
          _ ≤ (8 * Real.pi * (Real.sin (2 * Real.pi * v)) ^ 3) * Real.cos (2 * Real.pi * v) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsin3 (by positivity)) hcos (by norm_num) (by positivity)
      have hf'sq : 16 * Real.pi ^ 2 / u ^ 3 ≤ (f₀' v) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hf'_low 2
        have heq : (4 * Real.pi / (u * Real.sqrt u)) ^ 2 = 16 * Real.pi ^ 2 / u ^ 3 := by
          rw [div_pow, mul_pow, mul_pow, hsq_u]; ring
        linarith
      calc 16 * Real.pi ^ 2 * Real.exp (-10) * Real.exp u / u ^ 3
          = (Real.exp (-10) * Real.exp u) * (16 * Real.pi ^ 2 / u ^ 3) := by ring
        _ ≤ Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 :=
            mul_le_mul hexp_low hf'sq (by positivity) (le_of_lt (Real.exp_pos _))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_low
    calc δ * (16 * Real.pi ^ 2 * Real.exp (-10) * Real.exp u / u ^ 3)
        = (2 * δ - δ) * (16 * Real.pi ^ 2 * Real.exp (-10) * Real.exp u / u ^ 3) := by ring
      _ ≤ ∫ v in δ..(2 * δ), Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 := hconst_low
      _ ≤ ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 := hsub
  have houter_sub : ∫ y in (0:ℝ)..δ, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 ≤
      ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 :=
    integral_subinterval_le houter_cont (le_refl 0) (le_of_lt hδpos) hδ_le1
      (fun y _ => intervalIntegral.integral_nonneg (by norm_num) (fun v _ => by positivity))
  have houter_low : ∫ _ in (0:ℝ)..δ, δ * (16 * Real.pi ^ 2 * Real.exp (-10) * Real.exp u / u ^ 3) ≤
      ∫ y in (0:ℝ)..δ, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 :=
    intervalIntegral.integral_mono_on (le_of_lt hδpos) intervalIntegrable_const
      (houter_cont.intervalIntegrable 0 δ) hinner_low
  rw [intervalIntegral.integral_const, smul_eq_mul] at houter_low
  calc (4 * Real.pi ^ 2 * Real.exp (-10)) * Real.exp u / u ^ 2
      = 4 * u ^ 2 * ((δ - 0) * (δ * (16 * Real.pi ^ 2 * Real.exp (-10) * Real.exp u / u ^ 3))) := by
        dsimp only [δ]
        have hs0 : Real.sqrt u ≠ 0 := ne_of_gt hsq_pos
        have hu0 : u ≠ 0 := ne_of_gt hupos
        field_simp [hu0, hs0]
        rw [hsq_u]
        ring
    _ ≤ 4 * u ^ 2 * ∫ y in (0:ℝ)..δ, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 :=
        mul_le_mul_of_nonneg_left houter_low (by positivity)
    _ ≤ 4 * u ^ 2 * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 :=
        mul_le_mul_of_nonneg_left houter_sub (by positivity)

private noncomputable def H₀ (u y v : ℝ) : ℝ :=
  u ^ 2 * (4 * (g₀' y) ^ 2 * (g₀ v) ^ 2 + (g₀ y) ^ 2 * (g₀' v) ^ 2)

private lemma double_integral_Icc_congr {F G : ℝ → ℝ → ℝ} (h : ∀ y v, F y v = G y v) :
    (∫ y in Set.Icc (0:ℝ) 1, ∫ v in Set.Icc (0:ℝ) 1, F y v) =
    ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, G y v := by
  rw [integral_Icc_zero_one]
  congr 1; ext y
  rw [integral_Icc_zero_one]
  congr 1; ext v
  exact h y v

private lemma integral_H₀ (u : ℝ) :
    ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, H₀ u y v = 5 * Real.pi ^ 2 * u ^ 2 := by
  unfold H₀
  have hinner : ∀ y : ℝ,
      ∫ v in (0:ℝ)..1, u ^ 2 * (4 * (g₀' y) ^ 2 * (g₀ v) ^ 2 + (g₀ y) ^ 2 * (g₀' v) ^ 2) =
      u ^ 2 * (2 * (g₀' y) ^ 2 + 2 * Real.pi ^ 2 * (g₀ y) ^ 2) := by
    intro y
    have hi1 : IntervalIntegrable (fun v => 4 * (g₀' y) ^ 2 * (g₀ v) ^ 2) MeasureTheory.volume 0 1 := by
      unfold g₀; exact (by continuity : Continuous _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun v => (g₀ y) ^ 2 * (g₀' v) ^ 2) MeasureTheory.volume 0 1 := by
      unfold g₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_g₀_sq, integral_g₀'_sq]
    ring
  have houter : (fun y : ℝ => ∫ v in (0:ℝ)..1, u ^ 2 * (4 * (g₀' y) ^ 2 * (g₀ v) ^ 2 + (g₀ y) ^ 2 * (g₀' v) ^ 2)) =
      fun y => u ^ 2 * (2 * (g₀' y) ^ 2 + 2 * Real.pi ^ 2 * (g₀ y) ^ 2) := funext hinner
  rw [houter]
  have ho1 : IntervalIntegrable (fun y => 2 * (g₀' y) ^ 2) MeasureTheory.volume 0 1 := by
    unfold g₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
  have ho2 : IntervalIntegrable (fun y => 2 * Real.pi ^ 2 * (g₀ y) ^ 2) MeasureTheory.volume 0 1 := by
    unfold g₀; exact (by continuity : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ho1 ho2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_g₀'_sq, integral_g₀_sq]
  ring

private lemma integral_A₀_ge (u : ℝ) {n : ℝ} (hn : 0 < n) :
    10 * Real.pi ^ 2 * u ^ 2 ≤
      ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n) := by
  have hc1 : Continuous (fun _ : ℝ => ∫ v in (0:ℝ)..1, 4 * u ^ 2 * (f₀' v) ^ 2) := continuous_const
  have hc2_unc : Continuous (Function.uncurry fun y v : ℝ => 4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n) := by
    unfold Function.uncurry H₀ f₀' g₀ g₀'; continuity
  have hc2 : Continuous (fun y : ℝ => ∫ v in (0:ℝ)..1, (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2_unc 0 1
  have hle : ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, 4 * u ^ 2 * (f₀' v) ^ 2 ≤
      ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
    intro y _
    have hi1 : IntervalIntegrable (fun v => 4 * u ^ 2 * (f₀' v) ^ 2) MeasureTheory.volume 0 1 := by
      unfold f₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun v => 4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n) MeasureTheory.volume 0 1 := by
      unfold H₀ f₀' g₀ g₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
    apply intervalIntegral.integral_mono_on (by norm_num) hi1 hi2
    intro v _
    have hHnn : 0 ≤ H₀ u y v / n := by unfold H₀; positivity
    linarith
  have heval : ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, 4 * u ^ 2 * (f₀' v) ^ 2 = 10 * Real.pi ^ 2 * u ^ 2 := by
    have h1 : (fun _ : ℝ => ∫ v in (0:ℝ)..1, 4 * u ^ 2 * (f₀' v) ^ 2) = fun _ => 10 * Real.pi ^ 2 * u ^ 2 := by
      ext _; rw [intervalIntegral.integral_const_mul, integral_f₀'_sq]; ring
    rw [h1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

private lemma integral_exp_A₀_ge_T₁ (u : ℝ) {n : ℝ} (hn : 0 < n) :
    T₁ u ≤ ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n) := by
  unfold T₁
  have hT₁_rew : 4 * u ^ 2 * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2 =
      ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, 4 * u ^ 2 * (Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext y
    rw [← intervalIntegral.integral_const_mul]
  rw [hT₁_rew]
  have hc1_unc : Continuous (Function.uncurry fun y v : ℝ =>
      4 * u ^ 2 * (Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2)) := by
    unfold Function.uncurry g₀ f₀'; continuity
  have hc2_unc : Continuous (Function.uncurry fun y v : ℝ =>
      Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n)) := by
    unfold Function.uncurry H₀ g₀ g₀' f₀'; continuity
  have hc1 : Continuous (fun y : ℝ => ∫ v in (0:ℝ)..1, 4 * u ^ 2 * (Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1_unc 0 1
  have hc2 : Continuous (fun y : ℝ => ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2_unc 0 1
  apply intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
  intro y _
  have hi1 : IntervalIntegrable (fun v => 4 * u ^ 2 * (Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2))
      MeasureTheory.volume 0 1 := by
    unfold g₀ f₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun v => Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n))
      MeasureTheory.volume 0 1 := by
    unfold H₀ g₀ g₀' f₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
  apply intervalIntegral.integral_mono_on (by norm_num) hi1 hi2
  intro v _
  have hHnn : 0 ≤ H₀ u y v / n := by unfold H₀; positivity
  have hexp_nn : 0 ≤ Real.exp (u * g₀ y * g₀ v) := le_of_lt (Real.exp_pos _)
  nlinarith

private lemma integral_exp_A₀_split (u n : ℝ) :
    ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n) =
      T₁ u + (1 / n) * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v := by
  unfold T₁
  have hinner : ∀ y : ℝ,
      ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n) =
      (4 * u ^ 2) * (∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) +
      (1 / n) * (∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v) := by
    intro y
    have hrew : (fun v => Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n)) =
        fun v => (4 * u ^ 2) * (Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) +
          (1 / n) * (Real.exp (u * g₀ y * g₀ v) * H₀ u y v) := by
      ext v; ring
    rw [hrew]
    have hi1 : IntervalIntegrable (fun v => (4 * u ^ 2) * (Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2))
        MeasureTheory.volume 0 1 := by
      unfold g₀ f₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun v => (1 / n) * (Real.exp (u * g₀ y * g₀ v) * H₀ u y v))
        MeasureTheory.volume 0 1 := by
      unfold H₀ g₀ g₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hfun : (fun y : ℝ => ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n)) =
      fun y => (4 * u ^ 2) * (∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) +
        (1 / n) * (∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v) := funext hinner
  rw [hfun]
  have hc1_unc : Continuous (Function.uncurry fun y v : ℝ => Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2) := by
    unfold Function.uncurry g₀ f₀'; continuity
  have hc2_unc : Continuous (Function.uncurry fun y v : ℝ => Real.exp (u * g₀ y * g₀ v) * H₀ u y v) := by
    unfold Function.uncurry H₀ g₀ g₀'; continuity
  have ho1 : IntervalIntegrable (fun y => (4 * u ^ 2) * ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * (f₀' v) ^ 2)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1_unc 0 1)).intervalIntegrable 0 1
  have ho2 : IntervalIntegrable (fun y => (1 / n) * ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2_unc 0 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ho1 ho2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma integral_exp_mul_H₀_le {u : ℝ} (hu : 0 < u) :
    ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v ≤
      5 * Real.pi ^ 2 * u ^ 2 * Real.exp u := by
  have hrhs : 5 * Real.pi ^ 2 * u ^ 2 * Real.exp u =
      ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp u * H₀ u y v := by
    rw [mul_comm, ← integral_H₀ u, ← intervalIntegral.integral_const_mul]
    congr 1; ext y
    rw [← intervalIntegral.integral_const_mul]
  rw [hrhs]
  have hc1_unc : Continuous (Function.uncurry fun y v : ℝ => Real.exp (u * g₀ y * g₀ v) * H₀ u y v) := by
    unfold Function.uncurry H₀ g₀ g₀'; continuity
  have hc2_unc : Continuous (Function.uncurry fun y v : ℝ => Real.exp u * H₀ u y v) := by
    unfold Function.uncurry H₀ g₀ g₀'; continuity
  have ho1 : Continuous (fun y : ℝ => ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1_unc 0 1
  have ho2 : Continuous (fun y : ℝ => ∫ v in (0:ℝ)..1, Real.exp u * H₀ u y v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2_unc 0 1
  apply intervalIntegral.integral_mono_on (by norm_num) (ho1.intervalIntegrable 0 1) (ho2.intervalIntegrable 0 1)
  intro y _
  have hi1 : IntervalIntegrable (fun v => Real.exp (u * g₀ y * g₀ v) * H₀ u y v) MeasureTheory.volume 0 1 := by
    unfold H₀ g₀ g₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun v => Real.exp u * H₀ u y v) MeasureTheory.volume 0 1 := by
    unfold H₀ g₀ g₀'; exact (by continuity : Continuous _).intervalIntegrable 0 1
  apply intervalIntegral.integral_mono_on (by norm_num) hi1 hi2
  intro v _
  have hHnn : 0 ≤ H₀ u y v := by unfold H₀; positivity
  apply mul_le_mul_of_nonneg_right _ hHnn
  apply Real.exp_le_exp.mpr
  have hgg : g₀ y * g₀ v ≤ 1 := by
    calc g₀ y * g₀ v ≤ |g₀ y * g₀ v| := le_abs_self _
      _ = |g₀ y| * |g₀ v| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := mul_one 1
  nlinarith

private lemma intervalIntegrable_add_const_mul_f₀ (a b : ℝ) :
    IntervalIntegrable (fun v => a + b * f₀ v) MeasureTheory.volume 0 1 := by
  unfold f₀; exact (by continuity : Continuous _).intervalIntegrable 0 1

private lemma intervalIntegrable_const_mul_g₀ (c : ℝ) :
    IntervalIntegrable (fun v => c * g₀ v) MeasureTheory.volume 0 1 := by
  unfold g₀; exact (by continuity : Continuous _).intervalIntegrable 0 1

end Conjectures.TriangleLogSaving.Zj07Aux

theorem Conjectures.TriangleLogSaving.Zj07 : (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
∀ n : ℕ, N ≤ n → Even n →
  let I₀ := Set.Icc (0:ℝ) 1
  let J := Finset.Icc 1 n
  let u := Real.sqrt (Real.log n)
  let η := u / Real.sqrt n
  let g := fun y : ℝ => Real.cos (2*Real.pi*y)
  let f := fun v : ℝ => (Real.sin (2*Real.pi*v))^4
  let X := fun (j : ℕ) (y v : ℝ) =>
    3 + η * (2*(-1:ℝ)^j*f v + g y*g v/Real.sqrt n)
  let U := fun j (y v : ℝ) => deriv (fun t => X j t v) y
  let V := fun j (y v : ℝ) => deriv (X j y) v
  let Φ := fun y v => ∑ j ∈ J, X j y v
  let A := fun y v => ∑ j ∈ J, (4*(U j y v)^2+(V j y v)^2)
  let H := fun y v => 4*(∑ j ∈ J, U j y v)^2+(∑ j ∈ J, V j y v)^2
  let E := fun F : ℝ → ℝ → ℝ => ∫ y in I₀, ∫ v in I₀, F y v
  let T := E (fun y v => Real.exp (Φ y v)*A y v)
  let B := 4 * ∫ y in I₀, (∫ v in I₀, Real.exp (Φ y v/2) * (∑ j ∈ J, U j y v))^2
  (∀ j ∈ J, ∀ y v, 0 ≤ X j y v) ∧
  (∀ j ∈ J, ∀ y z, (∫ v in I₀, X j y v) = (∫ v in I₀, X j z v)) ∧
  E H ≤ E A ∧ 0 < T ∧
  c*u*Real.sqrt u*T ≤ B ∧ B ≤ C*u*Real.sqrt u*T) := by
  open Conjectures.TriangleLogSaving.Zj07Aux in
  refine ⟨(Real.pi ^ 2 * Real.exp (-10) / 4) / (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2),
    (768 * Real.pi ^ 4) / (4 * Real.pi ^ 2 * Real.exp (-10)), by positivity, by positivity,
    max 2 (Nat.ceil (Real.exp 10000)), le_max_left _ _, ?_⟩
  intro n hn heven
  dsimp only
  set I₀ := Set.Icc (0:ℝ) 1
  set J := Finset.Icc 1 n
  set u := Real.sqrt (Real.log n)
  set η := u / Real.sqrt n
  set g := fun y : ℝ => Real.cos (2 * Real.pi * y)
  set f := fun v : ℝ => (Real.sin (2 * Real.pi * v)) ^ 4
  set X := fun (j : ℕ) (y v : ℝ) => 3 + η * (2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n)
  set U := fun j (y v : ℝ) => deriv (fun t => X j t v) y
  set V := fun j (y v : ℝ) => deriv (X j y) v
  set Φ := fun y v => ∑ j ∈ J, X j y v
  set A := fun y v => ∑ j ∈ J, (4 * (U j y v) ^ 2 + (V j y v) ^ 2)
  set H := fun y v => 4 * (∑ j ∈ J, U j y v) ^ 2 + (∑ j ∈ J, V j y v) ^ 2
  set E := fun F : ℝ → ℝ → ℝ => ∫ y in I₀, ∫ v in I₀, F y v
  set T := E (fun y v => Real.exp (Φ y v) * A y v)
  set B := 4 * ∫ y in I₀, (∫ v in I₀, Real.exp (Φ y v / 2) * (∑ j ∈ J, U j y v)) ^ 2
  have hn_ge_exp : Real.exp 10000 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp 10000) ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 10000) hn_ge_exp
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hlog_ge : (10000 : ℝ) ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos 10000) hn_ge_exp
    rwa [Real.log_exp] at h
  have hu_ge : (100 : ℝ) ≤ u := by
    have h := Real.sqrt_le_sqrt hlog_ge
    rwa [show Real.sqrt 10000 = 100 by norm_num] at h
  have hu_pos : 0 < u := by linarith
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ n)
    simpa using this
  have hsqn_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hu_sq : u ^ 2 = Real.log n := Real.sq_sqrt (by linarith)
  have hexp_u2 : Real.exp (u ^ 2) = (n : ℝ) := by rw [hu_sq, Real.exp_log hn_pos]
  have hu6_le_n : u ^ 6 / 6 ≤ (n : ℝ) := by
    have h := pow_div_fact_le_exp 3 (u ^ 2) (sq_nonneg u)
    rw [hexp_u2, show (3 : ℕ).factorial = 6 by rfl] at h
    simpa [← pow_mul] using h
  have hu4_le_n : u ^ 4 ≤ (n : ℝ) := by nlinarith [sq_nonneg u]
  have h4u2_le_n : 4 * u ^ 2 ≤ (n : ℝ) := by nlinarith [sq_nonneg u]
  have hη_nonneg : 0 ≤ η := by positivity
  have hη_le : η ≤ 1 / 2 := by
    dsimp only [η]
    rw [div_le_iff₀ hsqn_pos]
    have h : (2 * u) ^ 2 ≤ (Real.sqrt n) ^ 2 := by rw [hsqn_sq]; linarith
    have h2 : 2 * u ≤ Real.sqrt n := by nlinarith
    linarith
  have hη_div : η / Real.sqrt n = u / (n : ℝ) := by
    dsimp only [η]
    rw [div_div, ← sq, hsqn_sq]
  have hη_sq : η ^ 2 = u ^ 2 / (n : ℝ) := by
    dsimp only [η]
    rw [div_pow, hsqn_sq]
  have hJ_card : (J.card : ℝ) = (n : ℝ) := by
    dsimp only [J]
    rw [Nat.card_Icc]
    simp
  have hsum_alt : ∑ j ∈ J, (-1 : ℝ) ^ j = 0 := sum_neg_one_pow_Icc_even heven
  have hU_eq : ∀ j y v, U j y v = (u / n) * g₀' y * g₀ v := by
    intro j y v
    have hd : HasDerivAt (fun t => X j t v) (η * (g₀' y * g₀ v / Real.sqrt n)) y := by
      dsimp only [X]
      have hg : HasDerivAt g (g₀' y) y := hasDerivAt_g₀ y
      have hterm : HasDerivAt (fun t => g t * g v / Real.sqrt n) (g₀' y * g v / Real.sqrt n) y :=
        (hg.mul_const (g v)).div_const (Real.sqrt n)
      have hsum : HasDerivAt (fun t => 2 * (-1 : ℝ) ^ j * f v + g t * g v / Real.sqrt n)
          (g₀' y * g v / Real.sqrt n) y := hterm.const_add (2 * (-1 : ℝ) ^ j * f v)
      have hmul : HasDerivAt (fun t => η * (2 * (-1 : ℝ) ^ j * f v + g t * g v / Real.sqrt n))
          (η * (g₀' y * g v / Real.sqrt n)) y := hsum.const_mul η
      exact hmul.const_add 3
    dsimp only [U]
    rw [hd.deriv]
    calc η * (g₀' y * g₀ v / Real.sqrt n)
        = (η / Real.sqrt n) * g₀' y * g₀ v := by ring
      _ = (u / n) * g₀' y * g₀ v := by rw [hη_div]
  have hV_eq : ∀ j y v, V j y v = 2 * (-1 : ℝ) ^ j * η * f₀' v + (u / n) * g₀ y * g₀' v := by
    intro j y v
    have hd : HasDerivAt (X j y) (η * (2 * (-1 : ℝ) ^ j * f₀' v + g₀ y * g₀' v / Real.sqrt n)) v := by
      dsimp only [X]
      have hf : HasDerivAt f (f₀' v) v := hasDerivAt_f₀ v
      have hg : HasDerivAt g (g₀' v) v := hasDerivAt_g₀ v
      have h1 : HasDerivAt (fun s => 2 * (-1 : ℝ) ^ j * f s) (2 * (-1 : ℝ) ^ j * f₀' v) v :=
        hf.const_mul (2 * (-1 : ℝ) ^ j)
      have h2 : HasDerivAt (fun s => g y * g s / Real.sqrt n) (g y * g₀' v / Real.sqrt n) v :=
        (hg.const_mul (g y)).div_const (Real.sqrt n)
      have hsum : HasDerivAt (fun s => 2 * (-1 : ℝ) ^ j * f s + g y * g s / Real.sqrt n)
          (2 * (-1 : ℝ) ^ j * f₀' v + g y * g₀' v / Real.sqrt n) v := h1.add h2
      have hmul := hsum.const_mul η
      exact hmul.const_add 3
    dsimp only [V]
    rw [hd.deriv]
    calc η * (2 * (-1 : ℝ) ^ j * f₀' v + g₀ y * g₀' v / Real.sqrt n)
        = 2 * (-1 : ℝ) ^ j * η * f₀' v + (η / Real.sqrt n) * g₀ y * g₀' v := by ring
      _ = 2 * (-1 : ℝ) ^ j * η * f₀' v + (u / n) * g₀ y * g₀' v := by rw [hη_div]
  have hΦ_eq : ∀ y v, Φ y v = 3 * n + u * g₀ y * g₀ v := by
    intro y v
    dsimp only [Φ, X]
    have hrew : ∀ j ∈ J,
        3 + η * (2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n) =
        (3 + (u / n) * g₀ y * g₀ v) + (2 * η * f₀ v) * (-1 : ℝ) ^ j := by
      intro j _
      calc 3 + η * (2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n)
          = (3 + (η / Real.sqrt n) * g₀ y * g₀ v) + (2 * η * f₀ v) * (-1 : ℝ) ^ j := by
            change _ = (3 + (η / Real.sqrt n) * g y * g v) + (2 * η * f v) * (-1 : ℝ) ^ j
            ring
        _ = (3 + (u / n) * g₀ y * g₀ v) + (2 * η * f₀ v) * (-1 : ℝ) ^ j := by rw [hη_div]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hJ_card, ← Finset.mul_sum, hsum_alt, mul_zero, add_zero]
    field_simp [hn_ne]
  have hsumU_eq : ∀ y v, ∑ j ∈ J, U j y v = u * g₀' y * g₀ v := by
    intro y v
    simp_rw [hU_eq]
    rw [Finset.sum_const, nsmul_eq_mul, hJ_card]
    field_simp [hn_ne]
  have hsumV_eq : ∀ y v, ∑ j ∈ J, V j y v = u * g₀ y * g₀' v := by
    intro y v
    simp_rw [hV_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hJ_card]
    have h1 : ∑ j ∈ J, 2 * (-1 : ℝ) ^ j * η * f₀' v = (2 * η * f₀' v) * ∑ j ∈ J, (-1 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, hsum_alt, mul_zero, zero_add]
    field_simp [hn_ne]
  have hH_eq : ∀ y v, H y v = H₀ u y v := by
    intro y v
    dsimp only [H]
    unfold H₀
    rw [hsumU_eq, hsumV_eq]
    ring
  have hA_eq : ∀ y v, A y v = 4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n := by
    intro y v
    dsimp only [A]
    have hrew : ∀ j ∈ J,
        4 * (U j y v) ^ 2 + (V j y v) ^ 2 =
        (4 * (u / n) ^ 2 * (g₀' y) ^ 2 * (g₀ v) ^ 2 + 4 * η ^ 2 * (f₀' v) ^ 2 +
          (u / n) ^ 2 * (g₀ y) ^ 2 * (g₀' v) ^ 2) +
        (4 * η * (u / n) * f₀' v * g₀ y * g₀' v) * (-1 : ℝ) ^ j := by
      intro j _
      rw [hU_eq, hV_eq]
      have hsq1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc 4 * ((u / n) * g₀' y * g₀ v) ^ 2 + (2 * (-1 : ℝ) ^ j * η * f₀' v + (u / n) * g₀ y * g₀' v) ^ 2
          = 4 * (u / n) ^ 2 * (g₀' y) ^ 2 * (g₀ v) ^ 2 +
            4 * ((-1 : ℝ) ^ j) ^ 2 * η ^ 2 * (f₀' v) ^ 2 +
            (u / n) ^ 2 * (g₀ y) ^ 2 * (g₀' v) ^ 2 +
            (4 * η * (u / n) * f₀' v * g₀ y * g₀' v) * (-1 : ℝ) ^ j := by ring
        _ = _ := by rw [hsq1]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hJ_card, ← Finset.mul_sum, hsum_alt, mul_zero, add_zero, hη_sq]
    unfold H₀
    field_simp [hn_ne]
    ring
  have h1_nonneg : ∀ j ∈ J, ∀ y v, 0 ≤ X j y v := by
    intro j _ y v
    dsimp only [X]
    have hf0 : 0 ≤ f v := by dsimp only [f]; positivity
    have hf1 : f v ≤ 1 := by
      dsimp only [f]
      have hs : (Real.sin (2 * Real.pi * v)) ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * v), sq_nonneg (Real.cos (2 * Real.pi * v))]
      have h4 := pow_le_pow_left₀ (sq_nonneg _) hs 2
      simpa [← pow_mul] using h4
    have h1j : |(-1 : ℝ) ^ j| = 1 := by simp
    have hgy : |g y| ≤ 1 := Real.abs_cos_le_one _
    have hgv : |g v| ≤ 1 := Real.abs_cos_le_one _
    have hgg : |g y * g v / Real.sqrt n| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hsqn_pos]
      calc |g y| * |g v| / Real.sqrt n ≤ 1 * 1 / 1 := by
            have hnum : |g y| * |g v| ≤ 1 * 1 := mul_le_mul hgy hgv (abs_nonneg _) (by norm_num)
            exact div_le_div₀ (by norm_num) hnum (by norm_num) hsqn_ge1
        _ = 1 := by norm_num
    have hbracket : |2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n| ≤ 3 := by
      calc |2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n|
          ≤ |2 * (-1 : ℝ) ^ j * f v| + |g y * g v / Real.sqrt n| := abs_add_le _ _
        _ = 2 * |(-1 : ℝ) ^ j| * |f v| + |g y * g v / Real.sqrt n| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * 1 * 1 + 1 := by
            rw [h1j, abs_of_nonneg hf0]; linarith
        _ = 3 := by norm_num
    have hprod : -3 / 2 ≤ η * (2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n) := by
      have habs : |η * (2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n)| ≤ 3 / 2 := by
        rw [abs_mul, abs_of_nonneg hη_nonneg]
        calc η * |2 * (-1 : ℝ) ^ j * f v + g y * g v / Real.sqrt n|
            ≤ (1 / 2) * 3 := mul_le_mul hη_le hbracket (abs_nonneg _) (by norm_num)
          _ = 3 / 2 := by norm_num
      linarith [(abs_le.mp habs).1]
    linarith
  have h2_const_int : ∀ j ∈ J, ∀ y z, (∫ v in I₀, X j y v) = (∫ v in I₀, X j z v) := by
    intro j _ y z
    have heval : ∀ w : ℝ, ∫ v in I₀, X j w v =
        ∫ v in (0:ℝ)..1, (3 + (2 * (-1 : ℝ) ^ j * η) * f₀ v) := by
      intro w
      dsimp only [I₀]
      rw [integral_Icc_zero_one]
      have hrew : (fun v => X j w v) =
          fun v => (3 + (2 * (-1 : ℝ) ^ j * η) * f₀ v) + (η * g w / Real.sqrt n) * g₀ v := by
        ext v; dsimp only [X]; change _ = (3 + (2 * (-1 : ℝ) ^ j * η) * f v) + (η * g w / Real.sqrt n) * g v; ring
      rw [hrew, intervalIntegral.integral_add
        (intervalIntegrable_add_const_mul_f₀ 3 (2 * (-1 : ℝ) ^ j * η))
        (intervalIntegrable_const_mul_g₀ (η * g w / Real.sqrt n)),
        intervalIntegral.integral_const_mul, integral_g₀_eq_zero, mul_zero, add_zero]
    rw [heval y, heval z]
  have hEH_val : E H = 5 * Real.pi ^ 2 * u ^ 2 := by
    dsimp only [E, I₀]
    rw [double_integral_Icc_congr hH_eq, integral_H₀]
  have hEA_ge : 10 * Real.pi ^ 2 * u ^ 2 ≤ E A := by
    dsimp only [E, I₀]
    rw [double_integral_Icc_congr hA_eq]
    exact integral_A₀_ge u hn_pos
  have h3_EHA : E H ≤ E A := by
    rw [hEH_val]
    have : 0 ≤ Real.pi ^ 2 * u ^ 2 := by positivity
    linarith
  set T₀ := ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
    Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n)
  have hT_fac : T = Real.exp (3 * n) * T₀ := by
    dsimp only [T, E, I₀, T₀]
    have hcongr : ∀ y v, Real.exp (Φ y v) * A y v =
        Real.exp (3 * n) * (Real.exp (u * g₀ y * g₀ v) * (4 * u ^ 2 * (f₀' v) ^ 2 + H₀ u y v / n)) := by
      intro y v
      rw [hΦ_eq, hA_eq, Real.exp_add]
      ring
    rw [double_integral_Icc_congr hcongr]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext y
    rw [intervalIntegral.integral_const_mul]
  have hB_fac : B = Real.exp (3 * n) * B₀ u := by
    dsimp only [B, B₀, I₀]
    rw [integral_Icc_zero_one]
    have hinner : ∀ y : ℝ,
        (∫ v in Set.Icc (0:ℝ) 1, Real.exp (Φ y v / 2) * ∑ j ∈ J, U j y v) ^ 2 =
        (Real.exp (3 * n) * u ^ 2) * ((g₀' y) ^ 2 * (IB u y) ^ 2) := by
      intro y
      rw [integral_Icc_zero_one]
      have hrew : (fun v => Real.exp (Φ y v / 2) * ∑ j ∈ J, U j y v) =
          fun v => (Real.exp (3 * n / 2) * u * g₀' y) * (Real.exp ((u / 2) * g₀ y * g₀ v) * g₀ v) := by
        ext v
        rw [hΦ_eq, hsumU_eq,
          show (3 * (n : ℝ) + u * g₀ y * g₀ v) / 2 = 3 * n / 2 + (u / 2) * g₀ y * g₀ v by ring,
          Real.exp_add]
        ring
      rw [hrew, intervalIntegral.integral_const_mul]
      change (Real.exp (3 * n / 2) * u * g₀' y * IB u y) ^ 2 = _
      have hexp2 : (Real.exp (3 * n / 2)) ^ 2 = Real.exp (3 * n) := by
        rw [sq, ← Real.exp_add]; ring_nf
      calc (Real.exp (3 * n / 2) * u * g₀' y * IB u y) ^ 2
          = (Real.exp (3 * n / 2)) ^ 2 * u ^ 2 * ((g₀' y) ^ 2 * (IB u y) ^ 2) := by ring
        _ = (Real.exp (3 * n) * u ^ 2) * ((g₀' y) ^ 2 * (IB u y) ^ 2) := by rw [hexp2]
    have hfun : (fun y : ℝ => (∫ v in Set.Icc (0:ℝ) 1, Real.exp (Φ y v / 2) * ∑ j ∈ J, U j y v) ^ 2) =
        fun y => (Real.exp (3 * n) * u ^ 2) * ((g₀' y) ^ 2 * (IB u y) ^ 2) := funext hinner
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  have hT₀_ge_T₁ : T₁ u ≤ T₀ := integral_exp_A₀_ge_T₁ u hn_pos
  have hT₀_le : T₀ ≤ (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * Real.exp u / u ^ 2 := by
    have hsplit : T₀ = T₁ u + (1 / n) * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v :=
      integral_exp_A₀_split u n
    have hT₂_le : (1 / n) * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v ≤
        5 * Real.pi ^ 2 * Real.exp u / u ^ 2 := by
      have hdiv : u ^ 2 / (n : ℝ) ≤ 1 / u ^ 2 := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        linarith
      calc (1 / n) * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v
          ≤ (1 / n) * (5 * Real.pi ^ 2 * u ^ 2 * Real.exp u) :=
            mul_le_mul_of_nonneg_left (integral_exp_mul_H₀_le hu_pos) (by positivity)
        _ = (5 * Real.pi ^ 2 * Real.exp u) * (u ^ 2 / n) := by ring
        _ ≤ (5 * Real.pi ^ 2 * Real.exp u) * (1 / u ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 5 * Real.pi ^ 2 * Real.exp u / u ^ 2 := by ring
    have hT₁_le := T₁_upper hu_pos
    rw [hsplit]
    calc T₁ u + (1 / n) * ∫ y in (0:ℝ)..1, ∫ v in (0:ℝ)..1, Real.exp (u * g₀ y * g₀ v) * H₀ u y v
        ≤ 51200 * Real.pi ^ 8 * Real.exp u / u ^ 2 + 5 * Real.pi ^ 2 * Real.exp u / u ^ 2 := by
          exact add_le_add hT₁_le hT₂_le
      _ = (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * Real.exp u / u ^ 2 := by ring
  have hT₀_low : (4 * Real.pi ^ 2 * Real.exp (-10)) * Real.exp u / u ^ 2 ≤ T₀ :=
    le_trans (T₁_lower hu_ge) hT₀_ge_T₁
  have hB₀_low : (Real.pi ^ 2 * Real.exp (-10) / 4) * Real.exp u / Real.sqrt u ≤ B₀ u :=
    B₀_lower hu_ge
  have hB₀_up : B₀ u ≤ 768 * Real.pi ^ 4 * Real.exp u / Real.sqrt u :=
    B₀_upper hu_pos
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (by positivity) hT₀_low
  have h4_Tpos : 0 < T := by rw [hT_fac]; positivity
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have h5_low :
      (Real.pi ^ 2 * Real.exp (-10) / 4) / (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * u * Real.sqrt u * T ≤ B := by
    rw [hT_fac, hB_fac]
    have h0 : (Real.pi ^ 2 * Real.exp (-10) / 4) / (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * u * Real.sqrt u * T₀ ≤ B₀ u := by
      calc (Real.pi ^ 2 * Real.exp (-10) / 4) / (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * u * Real.sqrt u * T₀
          ≤ (Real.pi ^ 2 * Real.exp (-10) / 4) / (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * u * Real.sqrt u *
              ((51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * Real.exp u / u ^ 2) :=
            mul_le_mul_of_nonneg_left hT₀_le (by positivity)
        _ = (Real.pi ^ 2 * Real.exp (-10) / 4) * Real.exp u / Real.sqrt u := by
            have hsu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
            have hd : (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) ≠ 0 := by positivity
            have hu0 : u ≠ 0 := ne_of_gt hu_pos
            have hs0 : Real.sqrt u ≠ 0 := ne_of_gt hsq_pos
            rw [eq_div_iff hs0]
            calc (Real.pi ^ 2 * Real.exp (-10) / 4) / (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * u * Real.sqrt u *
                  ((51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) * Real.exp u / u ^ 2) * Real.sqrt u
                = (Real.pi ^ 2 * Real.exp (-10) / 4) * Real.exp u *
                  ((51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2) / (51200 * Real.pi ^ 8 + 5 * Real.pi ^ 2)) *
                  (u * (Real.sqrt u * Real.sqrt u) / u ^ 2) := by ring
              _ = (Real.pi ^ 2 * Real.exp (-10) / 4) * Real.exp u * 1 * (u * u / u ^ 2) := by
                  rw [div_self hd, hsu]
              _ = (Real.pi ^ 2 * Real.exp (-10) / 4) * Real.exp u := by field_simp [hu0]
        _ ≤ B₀ u := hB₀_low
    have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt (Real.exp_pos (3 * n)))
    linarith
  have h6_up :
      B ≤ (768 * Real.pi ^ 4) / (4 * Real.pi ^ 2 * Real.exp (-10)) * u * Real.sqrt u * T := by
    rw [hT_fac, hB_fac]
    have h0 : B₀ u ≤ (768 * Real.pi ^ 4) / (4 * Real.pi ^ 2 * Real.exp (-10)) * u * Real.sqrt u * T₀ := by
      calc B₀ u
          ≤ 768 * Real.pi ^ 4 * Real.exp u / Real.sqrt u := hB₀_up
        _ = (768 * Real.pi ^ 4) / (4 * Real.pi ^ 2 * Real.exp (-10)) * u * Real.sqrt u *
              ((4 * Real.pi ^ 2 * Real.exp (-10)) * Real.exp u / u ^ 2) := by
            have hsu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
            have hd : (4 * Real.pi ^ 2 * Real.exp (-10)) ≠ 0 := by positivity
            have hu0 : u ≠ 0 := ne_of_gt hu_pos
            have hs0 : Real.sqrt u ≠ 0 := ne_of_gt hsq_pos
            rw [div_eq_iff hs0]
            calc 768 * Real.pi ^ 4 * Real.exp u
                = (768 * Real.pi ^ 4) * Real.exp u * 1 * (u * u / u ^ 2) := by field_simp [hu0]
              _ = (768 * Real.pi ^ 4) * Real.exp u *
                  ((4 * Real.pi ^ 2 * Real.exp (-10)) / (4 * Real.pi ^ 2 * Real.exp (-10))) *
                  (u * (Real.sqrt u * Real.sqrt u) / u ^ 2) := by rw [div_self hd, hsu]
              _ = (768 * Real.pi ^ 4) / (4 * Real.pi ^ 2 * Real.exp (-10)) * u * Real.sqrt u *
                  ((4 * Real.pi ^ 2 * Real.exp (-10)) * Real.exp u / u ^ 2) * Real.sqrt u := by ring
        _ ≤ (768 * Real.pi ^ 4) / (4 * Real.pi ^ 2 * Real.exp (-10)) * u * Real.sqrt u * T₀ :=
            mul_le_mul_of_nonneg_left hT₀_low (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt (Real.exp_pos (3 * n)))
    linarith
  exact ⟨h1_nonneg, h2_const_int, h3_EHA, h4_Tpos, h5_low, h6_up⟩
