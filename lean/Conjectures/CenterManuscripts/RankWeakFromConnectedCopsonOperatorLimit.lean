import Mathlib

noncomputable def auxPsi (k : ℕ) : ℝ :=
  if k = 0 then Real.log 2 else ((2 : ℝ) ^ k - 1) / (k : ℝ)

theorem auxPsiPos (k : ℕ) : 0 < auxPsi k := by
  unfold auxPsi
  by_cases hk : k = 0
  · rw [if_pos hk]
    exact Real.log_pos (by norm_num)
  · rw [if_neg hk]
    apply div_pos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)
    have h1 : (1 : ℝ) < (2 : ℝ) ^ k := by
      have h := Nat.one_le_pow k 2 (by norm_num)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) hk1
    linarith only [h1]

theorem auxPsiMono : StrictMono auxPsi := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
      show auxPsi 0 < auxPsi 1
      have hlog : Real.log 2 < 1 := by
        have h := Real.log_lt_sub_one_of_pos
          (show (0 : ℝ) < 2 by norm_num) (by norm_num)
        linarith only [h]
      unfold auxPsi
      norm_num
      exact hlog
  | succ m =>
      show auxPsi (m + 1) < auxPsi (m + 1 + 1)
      unfold auxPsi
      rw [if_neg (by omega), if_neg (by omega)]
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        push_cast
        linarith only [hm]
      have hpos2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by
        push_cast
        linarith only [hm]
      rw [lt_div_iff₀ hpos2, div_mul_eq_mul_div, div_lt_iff₀ hpos1]
      have hpow : (2 : ℝ) ^ (m + 1 + 1) = 2 * (2 : ℝ) ^ (m + 1) :=
        pow_succ' (2 : ℝ) (m + 1)
      have key : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (m + 1) :=
        mul_nonneg hm (pow_nonneg (by norm_num) _)
      have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) :=
        pow_pos (by norm_num) _
      push_cast
      rw [hpow]
      nlinarith only [key, hpowpos, hm]

theorem auxModel {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫ u in r..2 * r, u ^ n / u) = r ^ n * auxPsi n := by
  cases n with
  | zero =>
      simp only [pow_zero]
      unfold auxPsi
      have h0not : (0 : ℝ) ∉ Set.uIcc r (2 * r) := by
        rw [Set.uIcc_of_le (by linarith only [hr])]
        rintro ⟨h1, -⟩
        linarith only [h1, hr]
      rw [if_pos rfl, one_mul, integral_one_div h0not]
      congr 1
      field_simp
  | succ m =>
      have hcong : (∫ u in r..2 * r, u ^ (m + 1) / u) =
          ∫ u in r..2 * r, u ^ m := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith only [hr])] at hu
        have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hr hu.1)
        show u ^ (m + 1) / u = u ^ m
        rw [pow_succ' u m]
        exact mul_div_cancel_left₀ (u ^ m) hu0
      rw [hcong, integral_pow]
      unfold auxPsi
      rw [if_neg (by omega)]
      push_cast
      rw [mul_pow]
      field_simp

theorem auxCopson {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hφ : ContinuousOn φ (Set.Icc 0 δ)) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto
      (fun r : ℝ => (∫ u in r..2 * r, f u / u) / f r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (auxPsi n)) := by
  have hψpos : 0 < auxPsi n := auxPsiPos n
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / (4 * auxPsi n)) with hηdef
  have hη : 0 < η := lt_min (by norm_num)
    (div_pos hε (mul_pos (by norm_num) hψpos))
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηψ : η * auxPsi n ≤ ε / 4 := by
    have h := min_le_right (1 / 4 : ℝ) (ε / (4 * auxPsi n))
    rw [← hηdef, le_div_iff₀ (mul_pos (by norm_num) hψpos)] at h
    linarith only [h]
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousWithinAt_iff.mp
    (hφ 0 ⟨le_rfl, hδ.le⟩) (η * c) (mul_pos hη hc)
  refine ⟨min (δ / 2) (δ₁ / 2),
    lt_min (by linarith only [hδ]) (by linarith only [hδ₁]), ?_⟩
  intro r hr hdist
  have hrpos : 0 < r := hr
  have hrlt : r < min (δ / 2) (δ₁ / 2) := by
    have h : dist r 0 = r := by simp [abs_of_pos hrpos]
    rw [h] at hdist
    exact hdist
  have hrδ : 2 * r < δ := by
    have h := lt_of_lt_of_le hrlt (min_le_left (δ / 2) (δ₁ / 2))
    linarith only [h]
  have hrδ₁ : 2 * r < δ₁ := by
    have h := lt_of_lt_of_le hrlt (min_le_right (δ / 2) (δ₁ / 2))
    linarith only [h]
  have hφbound : ∀ u ∈ Set.Icc (0 : ℝ) (2 * r),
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
  have hfcont : ContinuousOn f (Set.Icc 0 (2 * r)) := by
    refine ContinuousOn.congr (f := fun u : ℝ => u ^ n * φ u) ?_ ?_
    · exact (continuous_pow n).continuousOn.mul
        (hφ.mono (Set.Icc_subset_Icc le_rfl hrδ.le))
    · intro u hu
      exact hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))
  have hsub : Set.Icc r (2 * r) ⊆ Set.Icc (0 : ℝ) (2 * r) :=
    Set.Icc_subset_Icc hrpos.le le_rfl
  have hne : ∀ u ∈ Set.Icc r (2 * r), u ≠ 0 := by
    intro u hu
    exact ne_of_gt (lt_of_lt_of_le hrpos hu.1)
  have hgInt : IntervalIntegrable (fun u : ℝ => f u / u)
      MeasureTheory.volume r (2 * r) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith only [hrpos])]
    exact (hfcont.mono hsub).div continuousOn_id hne
  have hmInt : ∀ k : ℝ, IntervalIntegrable
      (fun u : ℝ => k * (u ^ n / u)) MeasureTheory.volume r (2 * r) := by
    intro k
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith only [hrpos])]
    exact continuousOn_const.mul
      ((continuous_pow n).continuousOn.div continuousOn_id hne)
  have hpoint : ∀ u ∈ Set.Icc r (2 * r),
      ((1 - η) * c) * (u ^ n / u) ≤ f u / u ∧
      f u / u ≤ ((1 + η) * c) * (u ^ n / u) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hrpos hu.1
    have huδ : u ≤ δ := le_of_lt (lt_of_le_of_lt hu.2 hrδ)
    have hfu : f u / u = (u ^ n / u) * φ u := by
      rw [hf u hu0.le huδ]
      ring
    have hnn : (0 : ℝ) ≤ u ^ n / u :=
      div_nonneg (pow_nonneg hu0.le n) hu0.le
    have hbound := hφbound u ⟨hu0.le, hu.2⟩
    constructor
    · calc ((1 - η) * c) * (u ^ n / u)
          = (u ^ n / u) * ((1 - η) * c) := by ring
        _ ≤ (u ^ n / u) * φ u :=
            mul_le_mul_of_nonneg_left hbound.1 hnn
        _ = f u / u := hfu.symm
    · calc f u / u = (u ^ n / u) * φ u := hfu
        _ ≤ (u ^ n / u) * ((1 + η) * c) :=
            mul_le_mul_of_nonneg_left hbound.2 hnn
        _ = ((1 + η) * c) * (u ^ n / u) := by ring
  set N : ℝ := ∫ u in r..2 * r, f u / u with hNdef
  have hNlower : ((1 - η) * c) * (r ^ n * auxPsi n) ≤ N := by
    calc ((1 - η) * c) * (r ^ n * auxPsi n)
        = ∫ u in r..2 * r, ((1 - η) * c) * (u ^ n / u) := by
          rw [intervalIntegral.integral_const_mul, auxModel hrpos]
      _ ≤ N := by
          apply intervalIntegral.integral_mono_on
            (by linarith only [hrpos]) (hmInt _) hgInt
          intro u hu
          exact (hpoint u hu).1
  have hNupper : N ≤ ((1 + η) * c) * (r ^ n * auxPsi n) := by
    calc N ≤ ∫ u in r..2 * r, ((1 + η) * c) * (u ^ n / u) := by
          apply intervalIntegral.integral_mono_on
            (by linarith only [hrpos]) hgInt (hmInt _)
          intro u hu
          exact (hpoint u hu).2
      _ = ((1 + η) * c) * (r ^ n * auxPsi n) := by
          rw [intervalIntegral.integral_const_mul, auxModel hrpos]
  have h1mη : (0 : ℝ) < 1 - η := by linarith only [hη4]
  have h1pη : (0 : ℝ) < 1 + η := by linarith only [hη]
  have hDbounds : ((1 - η) * c) * r ^ n ≤ f r ∧
      f r ≤ ((1 + η) * c) * r ^ n := by
    have hbound := hφbound r ⟨hrpos.le, by linarith only [hrpos]⟩
    have hnn : (0 : ℝ) ≤ r ^ n := pow_nonneg hrpos.le n
    have hfr : f r = r ^ n * φ r :=
      hf r hrpos.le (le_of_lt (lt_of_le_of_lt
        (by linarith only [hrpos] : r ≤ 2 * r) hrδ))
    constructor
    · calc ((1 - η) * c) * r ^ n = r ^ n * ((1 - η) * c) := by ring
        _ ≤ r ^ n * φ r := mul_le_mul_of_nonneg_left hbound.1 hnn
        _ = f r := hfr.symm
    · calc f r = r ^ n * φ r := hfr
        _ ≤ r ^ n * ((1 + η) * c) :=
            mul_le_mul_of_nonneg_left hbound.2 hnn
        _ = ((1 + η) * c) * r ^ n := by ring
  have hDpos : 0 < f r := by
    apply lt_of_lt_of_le _ hDbounds.1
    exact mul_pos (mul_pos h1mη hc) (pow_pos hrpos n)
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
  have hDbounds2 : α * auxPsi n ≤ N / f r ∧
      N / f r ≤ β * auxPsi n := by
    constructor
    · rw [le_div_iff₀ hDpos]
      calc α * auxPsi n * f r
          ≤ α * auxPsi n * (((1 + η) * c) * r ^ n) := by
            apply mul_le_mul_of_nonneg_left hDbounds.2
              (mul_nonneg hαpos.le hψpos.le)
        _ = ((1 - η) * c) * (r ^ n * auxPsi n) := by
            rw [hαdef]
            field_simp
        _ ≤ N := hNlower
    · rw [div_le_iff₀ hDpos]
      calc N ≤ ((1 + η) * c) * (r ^ n * auxPsi n) := hNupper
        _ = β * auxPsi n * (((1 - η) * c) * r ^ n) := by
            rw [hβdef]
            field_simp
        _ ≤ β * auxPsi n * f r := by
            apply mul_le_mul_of_nonneg_left hDbounds.1
              (mul_nonneg hβpos.le hψpos.le)
  have hdistψ : dist (N / f r) (auxPsi n) ≤ 3 * η * auxPsi n := by
    rw [dist_eq_norm, Real.norm_eq_abs, abs_le]
    constructor
    · have h1 : (1 - α) * auxPsi n ≤ 3 * η * auxPsi n := by
        have h2 : (1 - α) * auxPsi n ≤ (3 * η) * auxPsi n :=
          mul_le_mul_of_nonneg_right (by linarith only [hαge])
            hψpos.le
        linarith only [h2]
      nlinarith only [hDbounds2.1, h1]
    · have h1 : (β - 1) * auxPsi n ≤ 3 * η * auxPsi n := by
        have h2 : (β - 1) * auxPsi n ≤ (3 * η) * auxPsi n :=
          mul_le_mul_of_nonneg_right (by linarith only [hβle])
            hψpos.le
        linarith only [h2]
      nlinarith only [hDbounds2.2, h1]
  apply lt_of_le_of_lt hdistψ
  have h3 : 3 * η * auxPsi n ≤ 3 * ε / 4 := by
    linarith only [hηψ]
  linarith only [h3, hε]

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCopsonOperatorLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (∫ u in r..2 * r, ‖L (1 + ((u : ℝ) : ℂ))‖ / u) / ‖L (1 + ((r : ℝ) : ℂ))‖) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (if Module.finrank ℤ E.toAffine.Point = 0 then Real.log 2 else ((2 : ℝ) ^ Module.finrank ℤ E.toAffine.Point - 1) / (Module.finrank ℤ E.toAffine.Point : ℝ))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hCop, L', hL'mer, hL'agree⟩ := h E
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
  have hlim := auxCopson (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have hCop' : Filter.Tendsto
      (fun r : ℝ => (∫ u in r..2 * r,
        ‖L (1 + ((u : ℝ) : ℂ))‖ / u) /
        ‖L (1 + ((r : ℝ) : ℂ))‖)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (auxPsi R)) := hCop
  have heqR : auxPsi n = auxPsi R :=
    tendsto_nhds_unique hlim hCop'
  have hnR : n = R := auxPsiMono.injective heqR
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
