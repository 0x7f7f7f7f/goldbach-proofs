import Mathlib

theorem auxThreshold {L : ℂ → ℂ} {n k : ℕ} {δ c₁ c₂ : ℝ} (hδ : 0 < δ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
      c₁ * u ^ n ≤ ‖L (1 + ((u : ℝ) : ℂ))‖ ∧ ‖L (1 + ((u : ℝ) : ℂ))‖ ≤ c₂ * u ^ n)
    (hcont : ContinuousOn
      (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖ ^ (-(1 : ℝ) / ((k : ℝ) + 1)))
      (Set.Ioo 0 δ)) :
    MeasureTheory.IntegrableOn
        (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖ ^ (-(1 : ℝ) / ((k : ℝ) + 1)))
        (Set.Ioo 0 δ) ↔
      (n : ℝ) / ((k : ℝ) + 1) < 1 := by
  set e : ℝ := -(1 : ℝ) / ((k : ℝ) + 1) with he
  set α : ℝ := (n : ℝ) / ((k : ℝ) + 1) with hα
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have he0 : e ≤ 0 := by
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hk.le
  have hpow : ∀ u : ℝ, 0 < u → ∀ c : ℝ, 0 < c →
      (c * u ^ n) ^ e = c ^ e * u ^ (-α) := by
    intro u hu c hc
    rw [Real.mul_rpow hc.le (pow_nonneg hu.le n)]
    congr 1
    rw [← Real.rpow_natCast u n, ← Real.rpow_mul hu.le]
    congr 1
    rw [he, hα]
    ring
  have hupper : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
      ‖L (1 + ((u : ℝ) : ℂ))‖ ^ e ≤ c₁ ^ e * u ^ (-α) := by
    intro u hu
    have hpos : 0 < c₁ * u ^ n := mul_pos hc₁ (pow_pos hu.1 n)
    calc ‖L (1 + ((u : ℝ) : ℂ))‖ ^ e ≤ (c₁ * u ^ n) ^ e :=
          Real.rpow_le_rpow_of_nonpos hpos (hbound u hu).1 he0
      _ = c₁ ^ e * u ^ (-α) := hpow u hu.1 c₁ hc₁
  have hlower : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
      c₂ ^ e * u ^ (-α) ≤ ‖L (1 + ((u : ℝ) : ℂ))‖ ^ e := by
    intro u hu
    have hpos : 0 < ‖L (1 + ((u : ℝ) : ℂ))‖ :=
      lt_of_lt_of_le (mul_pos hc₁ (pow_pos hu.1 n)) (hbound u hu).1
    calc c₂ ^ e * u ^ (-α) = (c₂ * u ^ n) ^ e := (hpow u hu.1 c₂ hc₂).symm
      _ ≤ ‖L (1 + ((u : ℝ) : ℂ))‖ ^ e :=
          Real.rpow_le_rpow_of_nonpos hpos (hbound u hu).2 he0
  have hrpow_int : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-α))
      (Set.Ioo 0 δ) ↔ α < 1 := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
    constructor <;> intro h <;> linarith
  constructor
  · intro hint
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ => c₂ ^ e * u ^ (-α))
        (MeasureTheory.volume.restrict (Set.Ioo 0 δ)) := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
      refine ContinuousOn.mul continuousOn_const ?_
      apply ContinuousOn.rpow_const continuousOn_id
      intro u hu
      exact Or.inl (ne_of_gt hu.1)
    have hle : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioo 0 δ)),
        ‖c₂ ^ e * u ^ (-α)‖ ≤ ‖L (1 + ((u : ℝ) : ℂ))‖ ^ e := by
      apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo
      intro u hu
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hc₂.le e)
          (Real.rpow_nonneg hu.1.le (-α)))]
      exact hlower u hu
    have hint₂ : MeasureTheory.IntegrableOn (fun u : ℝ => c₂ ^ e * u ^ (-α))
        (Set.Ioo 0 δ) :=
      MeasureTheory.Integrable.mono' hint hmeas hle
    have hc₂e : c₂ ^ e ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc₂ e)
    have hint₃ : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-α))
        (Set.Ioo 0 δ) := by
      have h := MeasureTheory.Integrable.const_mul hint₂ (c₂ ^ e)⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hc₂e, one_mul] at h
      exact h
    exact hrpow_int.mp hint₃
  · intro hαlt
    have hint₁ : MeasureTheory.IntegrableOn (fun u : ℝ => c₁ ^ e * u ^ (-α))
        (Set.Ioo 0 δ) :=
      MeasureTheory.Integrable.const_mul (hrpow_int.mpr hαlt) (c₁ ^ e)
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖ ^ e)
        (MeasureTheory.volume.restrict (Set.Ioo 0 δ)) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    have hle : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioo 0 δ)),
        ‖‖L (1 + ((u : ℝ) : ℂ))‖ ^ e‖ ≤ c₁ ^ e * u ^ (-α) := by
      apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo
      intro u hu
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) e)]
      exact hupper u hu
    exact MeasureTheory.Integrable.mono' hint₁ hmeas hle

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedIntegrabilityThreshold : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → ∀ δ : ℝ, 0 < δ → ¬ MeasureTheory.IntegrableOn (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖ ^ (-(1 : ℝ) / ((k : ℝ) + 1))) (Set.Ioo 0 δ)) ∧ (Module.finrank ℤ E.toAffine.Point = k → ∃ δ : ℝ, 0 < δ ∧ MeasureTheory.IntegrableOn (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖ ^ (-(1 : ℝ) / ((k : ℝ) + 1))) (Set.Ioo 0 δ))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hthresh, L', hL'mer, hL'agree⟩ := h E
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
      L w = (w - 1) ^ n • g w ∧ ‖g 1‖ / 2 ≤ ‖g w‖ ∧ ‖g w‖ ≤ 2 * ‖g 1‖ ∧
        AnalyticAt ℂ L w := by
    have h1 : ∀ᶠ w : ℂ in nhds (1 : ℂ), L w = (w - 1) ^ n • g w := hfact
    have h2 : ∀ᶠ w : ℂ in nhds (1 : ℂ),
        ‖g 1‖ / 2 ≤ ‖g w‖ ∧ ‖g w‖ ≤ 2 * ‖g 1‖ := by
      have hmem : ∀ᶠ w : ℂ in nhds (1 : ℂ),
          ‖g w‖ ∈ Set.Ioo (‖g 1‖ / 2) (2 * ‖g 1‖) :=
        hg_analytic.continuousAt.norm.eventually_mem
          (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hmem] with w hw
      exact ⟨hw.1.le, hw.2.le⟩
    have h3 : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ L w :=
      hLanalytic.eventually_analyticAt
    have hall := h1.and (h2.and h3)
    rw [Metric.eventually_nhds_iff] at hall
    obtain ⟨δ, hδpos, hδ⟩ := hall
    exact ⟨δ, hδpos, fun w hw => by
      obtain ⟨ha, ⟨hb, hcc⟩, hd⟩ := hδ hw
      exact ⟨ha, hb, hcc, hd⟩⟩
  have hdist_of_mem : ∀ u ∈ Set.Ioo (0 : ℝ) δ, dist (1 + ((u : ℝ) : ℂ)) 1 < δ := by
    intro u hu
    have : dist (1 + ((u : ℝ) : ℂ)) 1 = u := by
      rw [dist_eq_norm]
      simp [abs_of_pos hu.1]
    rw [this]
    exact hu.2
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
      (‖g 1‖ / 2) * u ^ n ≤ ‖L (1 + ((u : ℝ) : ℂ))‖ ∧
        ‖L (1 + ((u : ℝ) : ℂ))‖ ≤ (2 * ‖g 1‖) * u ^ n := by
    intro u hu
    obtain ⟨hfactu, hglo, hghi, -⟩ := hδ _ (hdist_of_mem u hu)
    have hnorm : ‖L (1 + ((u : ℝ) : ℂ))‖ = u ^ n * ‖g (1 + ((u : ℝ) : ℂ))‖ := by
      rw [hfactu, norm_smul]
      congr 1
      simp [norm_pow, abs_of_pos hu.1]
    constructor
    · rw [hnorm, mul_comm (‖g 1‖ / 2) (u ^ n)]
      exact mul_le_mul_of_nonneg_left hglo (pow_nonneg hu.1.le n)
    · rw [hnorm, mul_comm (2 * ‖g 1‖) (u ^ n)]
      exact mul_le_mul_of_nonneg_left hghi (pow_nonneg hu.1.le n)
  have hcont : ∀ k : ℕ, ContinuousOn
      (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖ ^ (-(1 : ℝ) / ((k : ℝ) + 1)))
      (Set.Ioo 0 δ) := by
    intro k
    apply ContinuousOn.rpow_const
    · apply ContinuousOn.norm
      intro u hu
      have hana : AnalyticAt ℂ L (1 + ((u : ℝ) : ℂ)) :=
        (hδ _ (hdist_of_mem u hu)).2.2.2
      have hpath : ContinuousAt (fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ)) u := by
        fun_prop
      have hcontu : ContinuousAt (fun u : ℝ => L (1 + ((u : ℝ) : ℂ))) u :=
        hana.continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ)) hpath
      exact hcontu.continuousWithinAt
    · intro u hu
      left
      exact ne_of_gt (lt_of_lt_of_le
        (mul_pos (by linarith) (pow_pos hu.1 n)) (hbound u hu).1)
  have hiff : ∀ (k : ℕ) (δ' : ℝ), 0 < δ' → δ' ≤ δ →
      (MeasureTheory.IntegrableOn
        (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖ ^ (-(1 : ℝ) / ((k : ℝ) + 1)))
        (Set.Ioo 0 δ') ↔ (n : ℝ) / ((k : ℝ) + 1) < 1) := by
    intro k δ' hδ' hδ'le
    refine auxThreshold hδ' (c₁ := ‖g 1‖ / 2) (c₂ := 2 * ‖g 1‖)
      (by linarith) (by linarith) ?_ ?_
    · intro u hu
      exact hbound u ⟨hu.1, lt_of_lt_of_le hu.2 hδ'le⟩
    · exact (hcont k).mono (Set.Ioo_subset_Ioo le_rfl hδ'le)
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have hnR : n = R := by
    rcases lt_trichotomy n R with hlt | heq' | hgt
    · have hα : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact absurd ((hiff n δ hδpos le_rfl).mpr hα)
        ((hthresh n).1 hlt δ hδpos)
    · exact heq'
    · obtain ⟨δ', hδ'pos, hint⟩ := (hthresh R).2 rfl
      have hα : ¬ (n : ℝ) / ((R : ℝ) + 1) < 1 := by
        rw [not_lt, le_div_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) + 1)]
        have hle : R + 1 ≤ n := hgt
        have hle' : ((R + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
        push_cast at hle'
        linarith
      have hint' := hint.mono_set
        (Set.Ioo_subset_Ioo le_rfl (min_le_right δ δ'))
      exact absurd ((hiff R (min δ δ') (lt_min hδpos hδ'pos)
        (min_le_left δ δ')).mp hint') hα
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
