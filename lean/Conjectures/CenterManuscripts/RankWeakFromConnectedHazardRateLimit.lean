import Mathlib

theorem auxHazard {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hφ : ContinuousOn φ (Set.Icc 0 δ)) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto (fun r : ℝ => r * f (r / 2) / ∫ u in (r / 2)..r, f u)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (2 * ((n : ℝ) + 1) / ((2 : ℝ) ^ (n + 1) - 1))) := by
  set H : ℝ := 2 * ((n : ℝ) + 1) / ((2 : ℝ) ^ (n + 1) - 1) with hHdef
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2n1 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    nlinarith [h2n]
  have hH : 0 < H := by
    rw [hHdef]
    apply div_pos
    · have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · linarith [h2n1]
  have hcne : c ≠ 0 := ne_of_gt hc
  have hn1ne : ((n : ℝ) + 1) ≠ 0 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / (4 * H)) with hηdef
  have hη : 0 < η :=
    lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) hH))
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / (4 * H) := min_le_right _ _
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
    constructor <;> linarith [h'.1, h'.2]
  have hfcont : ContinuousOn f (Set.Icc 0 r) := by
    refine ContinuousOn.congr (f := fun u : ℝ => u ^ n * φ u) ?_ ?_
    · exact (continuous_pow n).continuousOn.mul
        (hφ.mono (Set.Icc_subset_Icc le_rfl hrδ.le))
    · intro u hu
      exact hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))
  have hr2 : (0 : ℝ) ≤ r / 2 := by linarith [hrpos]
  have hr2r : r / 2 ≤ r := by linarith [hrpos]
  set M : ℝ := c * r ^ (n + 1) / (2 : ℝ) ^ n with hMdef
  set P : ℝ := c * (r ^ (n + 1) - (r / 2) ^ (n + 1)) / ((n : ℝ) + 1) with hPdef
  have hM : 0 < M := by
    rw [hMdef]
    apply div_pos (mul_pos hc (pow_pos hrpos _)) (pow_pos (by norm_num) _)
  have hP : 0 < P := by
    rw [hPdef]
    apply div_pos _ (by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
    apply mul_pos hc
    have h := pow_lt_pow_left₀ (show r / 2 < r by linarith [hrpos]) hr2 (by omega : n + 1 ≠ 0)
    linarith [h]
  have hHP : H * P = M := by
    have hs : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hden : (2 : ℝ) ^ n * 2 - 1 ≠ 0 := by nlinarith [h2n]
    rw [hHdef, hPdef, hMdef, div_pow, pow_succ]
    field_simp
    have hden2 : (-1 + (2 : ℝ) ^ n * 2) ≠ 0 := by nlinarith [h2n]
    have hinv := inv_mul_cancel₀ hden2
    linear_combination hinv
  have hNbound : (1 - η) * M ≤ r * f (r / 2) ∧
      r * f (r / 2) ≤ (1 + η) * M := by
    have hmem : r / 2 ∈ Set.Icc (0 : ℝ) r := ⟨hr2, hr2r⟩
    obtain ⟨hlo, hhi⟩ := hφbound (r / 2) hmem
    have hfeq : f (r / 2) = (r / 2) ^ n * φ (r / 2) :=
      hf (r / 2) hr2 (le_of_lt (lt_of_le_of_lt hr2r hrδ))
    have hq : (0 : ℝ) < r * (r / 2) ^ n :=
      mul_pos hrpos (pow_pos (by linarith [hrpos]) _)
    have hMq : M = (r * (r / 2) ^ n) * c := by
      have hs2 : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hMdef, div_pow, pow_succ]
      field_simp
    constructor
    · calc (1 - η) * M = (r * (r / 2) ^ n) * ((1 - η) * c) := by
            rw [hMq]; ring
        _ ≤ (r * (r / 2) ^ n) * φ (r / 2) :=
            mul_le_mul_of_nonneg_left hlo hq.le
        _ = r * f (r / 2) := by rw [hfeq]; ring
    · calc r * f (r / 2) = (r * (r / 2) ^ n) * φ (r / 2) := by
            rw [hfeq]; ring
        _ ≤ (r * (r / 2) ^ n) * ((1 + η) * c) :=
            mul_le_mul_of_nonneg_left hhi hq.le
        _ = (1 + η) * M := by rw [hMq]; ring
  have hDbound : (1 - η) * P ≤ ∫ u in (r / 2)..r, f u ∧
      (∫ u in (r / 2)..r, f u) ≤ (1 + η) * P := by
    have hfInt : IntervalIntegrable f MeasureTheory.volume (r / 2) r := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hr2r]
      exact hfcont.mono (Set.Icc_subset_Icc hr2 le_rfl)
    have hpowInt : ∀ k : ℝ, IntervalIntegrable (fun u : ℝ => k * u ^ n)
        MeasureTheory.volume (r / 2) r := fun k =>
      (continuousOn_const.mul (continuous_pow n).continuousOn).intervalIntegrable
    have hpoint : ∀ u ∈ Set.Icc (r / 2) r,
        ((1 - η) * c) * u ^ n ≤ f u ∧ f u ≤ ((1 + η) * c) * u ^ n := by
      intro u hu
      have hur : u ∈ Set.Icc (0 : ℝ) r := ⟨le_trans hr2 hu.1, hu.2⟩
      rw [hf u hur.1 (le_of_lt (lt_of_le_of_lt hur.2 hrδ))]
      constructor
      · have h := mul_le_mul_of_nonneg_left (hφbound u hur).1
          (pow_nonneg hur.1 n)
        have e : ((1 - η) * c) * u ^ n = u ^ n * ((1 - η) * c) := by ring
        rw [e]
        exact h
      · have h := mul_le_mul_of_nonneg_left (hφbound u hur).2
          (pow_nonneg hur.1 n)
        have e : ((1 + η) * c) * u ^ n = u ^ n * ((1 + η) * c) := by ring
        rw [e]
        exact h
    have hint : ∀ k : ℝ, (∫ u in (r / 2)..r, k * u ^ n) = k * P / c := by
      intro k
      rw [intervalIntegral.integral_const_mul, integral_pow, hPdef]
      field_simp
    constructor
    · calc (1 - η) * P = ∫ u in (r / 2)..r, ((1 - η) * c) * u ^ n := by
            rw [hint]
            field_simp
        _ ≤ ∫ u in (r / 2)..r, f u := by
            apply intervalIntegral.integral_mono_on hr2r (hpowInt _) hfInt
            intro u hu
            exact (hpoint u hu).1
    · calc (∫ u in (r / 2)..r, f u)
          ≤ ∫ u in (r / 2)..r, ((1 + η) * c) * u ^ n := by
            apply intervalIntegral.integral_mono_on hr2r hfInt (hpowInt _)
            intro u hu
            exact (hpoint u hu).2
        _ = (1 + η) * P := by
            rw [hint]
            field_simp
  have hDpos : 0 < ∫ u in (r / 2)..r, f u := by
    apply lt_of_lt_of_le _ hDbound.1
    apply mul_pos _ hP
    linarith [hη4]
  have hratio_lo : (1 - 3 * η) * H ≤
      r * f (r / 2) / ∫ u in (r / 2)..r, f u := by
    rw [le_div_iff₀ hDpos]
    calc (1 - 3 * η) * H * (∫ u in (r / 2)..r, f u)
        ≤ (1 - 3 * η) * H * ((1 + η) * P) := by
          apply mul_le_mul_of_nonneg_left hDbound.2
          apply mul_nonneg _ hH.le
          linarith [hη4]
      _ ≤ (1 - η) * M := by
          have e : (1 - 3 * η) * H * ((1 + η) * P) =
              ((1 - 3 * η) * (1 + η)) * (H * P) := by ring
          rw [e, hHP]
          apply mul_le_mul_of_nonneg_right _ hM.le
          nlinarith [hη, sq_nonneg η]
      _ ≤ r * f (r / 2) := hNbound.1
  have hratio_hi : r * f (r / 2) / ∫ u in (r / 2)..r, f u ≤
      (1 + 3 * η) * H := by
    rw [div_le_iff₀ hDpos]
    calc r * f (r / 2) ≤ (1 + η) * M := hNbound.2
      _ ≤ (1 + 3 * η) * H * ((1 - η) * P) := by
          have e : (1 + 3 * η) * H * ((1 - η) * P) =
              ((1 + 3 * η) * (1 - η)) * (H * P) := by ring
          rw [e, hHP]
          apply mul_le_mul_of_nonneg_right _ hM.le
          nlinarith [hη, hη4, sq_nonneg η]
      _ ≤ (1 + 3 * η) * H * (∫ u in (r / 2)..r, f u) := by
          apply mul_le_mul_of_nonneg_left hDbound.1
          apply mul_nonneg _ hH.le
          linarith [hη]
  have hdiff : dist (r * f (r / 2) / ∫ u in (r / 2)..r, f u) H ≤ 3 * η * H := by
    rw [dist_eq_norm, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hratio_lo, hratio_hi, hH, hη]
  apply lt_of_le_of_lt hdiff
  have h1 : 3 * η * H ≤ 3 * (ε / (4 * H)) * H :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hηε (by norm_num)) hH.le
  have h2 : 3 * (ε / (4 * H)) * H = 3 * ε / 4 := by
    field_simp
  linarith [h1, h2, hε]

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedHazardRateLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => r * ‖L (1 + (((r / 2 : ℝ)) : ℂ))‖ / ∫ u in (r / 2)..r, ‖L (1 + ((u : ℝ) : ℂ))‖) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (2 * ((Module.finrank ℤ E.toAffine.Point : ℝ) + 1) / ((2 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point + 1) - 1))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hHaz, L', hL'mer, hL'agree⟩ := h E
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
  have hlim := auxHazard (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have heqR : 2 * ((n : ℝ) + 1) / ((2 : ℝ) ^ (n + 1) - 1) =
      2 * ((R : ℝ) + 1) / ((2 : ℝ) ^ (R + 1) - 1) :=
    tendsto_nhds_unique hlim hHaz
  have hnR : n = R := by
    have hanti : StrictAnti
        (fun k : ℕ => 2 * ((k : ℝ) + 1) / ((2 : ℝ) ^ (k + 1) - 1)) := by
      apply strictAnti_nat_of_succ_lt
      intro k
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hs : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [h2k]
      have hpow2 : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        ring
      show 2 * (((k + 1 : ℕ) : ℝ) + 1) / ((2 : ℝ) ^ (k + 1 + 1) - 1) <
        2 * ((k : ℝ) + 1) / ((2 : ℝ) ^ (k + 1) - 1)
      rw [hpow2, div_lt_div_iff₀ (by linarith [hs]) (by linarith [hs])]
      push_cast
      nlinarith [hk, hs, mul_nonneg hk (le_trans (by norm_num) hs)]
    exact hanti.injective heqR
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
