import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedDyadicCesaroLogMean : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ Filter.Tendsto (fun N : ℕ => (Finset.sum (Finset.range N) (fun k => Real.log ‖L (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖)) / (N : ℝ) ^ 2) Filter.atTop (nhds (-(Real.log 2 / 2) * (Module.finrank ℤ E.toAffine.Point : ℝ)))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h
  obtain ⟨hsrc, hglob⟩ := h
  intro E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hLne, hlim⟩ := hsrc E
  obtain ⟨L2, hL2mer, hL2agree⟩ := hglob E
  refine ⟨L2, ⟨hL2mer, hL2agree⟩, ?_⟩
  have hdiff : MeromorphicOn (L - L2) U := hLmer.sub hL2mer.meromorphicOn
  have htop0 : meromorphicOrderAt (L - L2) s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hev : ∀ᶠ z in nhds s0, (L - L2) z = 0 := by
      filter_upwards [hUopen.mem_nhds hs0U, (Complex.continuous_re.tendsto s0).eventually (eventually_gt_nhds hs0re)] with z hzU hzre
      rw [Pi.sub_apply, hLagree z hzU hzre, hL2agree z hzre, sub_self]
    exact hev.filter_mono nhdsWithin_le_nhds
  have htop1 : meromorphicOrderAt (L - L2) 1 = ⊤ :=
    hdiff.meromorphicOrderAt_eq_top_of_isPreconnected hUconn.isPreconnected hs0U h1U htop0
  have hEq : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L2 := by
    have h0 := meromorphicOrderAt_eq_top_iff.mp htop1
    filter_upwards [h0] with z hz
    rw [Pi.sub_apply, sub_eq_zero] at hz
    exact hz
  have horder2 : meromorphicOrderAt L2 1 = meromorphicOrderAt L 1 :=
    (meromorphicOrderAt_congr hEq).symm
  have hLmerAt : MeromorphicAt L 1 := hLmer 1 h1U
  have hne_top : meromorphicOrderAt L 1 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hLmerAt).mpr hLne
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (meromorphicOrderAt_ne_top_iff hLmerAt).mp hne_top
  set n : ℤ := (meromorphicOrderAt L 1).untop₀ with hn_def
  have horder : meromorphicOrderAt L 1 = (n : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hne_top).symm
  have hc : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
  obtain ⟨V, hVopen, h1V, hVsub⟩ := mem_nhdsWithin.mp hg_eq
  have hgood : ∀ᶠ w in nhds (1 : ℂ), w ∈ V ∧ ‖g 1‖ / 2 < ‖g w‖ ∧ ‖g w‖ < 2 * ‖g 1‖ := by
    have hgt : ∀ᶠ w in nhds (1 : ℂ), ‖g 1‖ / 2 < ‖g w‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_gt_nhds (half_lt_self hc))
    have hlt : ∀ᶠ w in nhds (1 : ℂ), ‖g w‖ < 2 * ‖g 1‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_lt_nhds (by linarith [hc] : ‖g 1‖ < 2 * ‖g 1‖))
    filter_upwards [hVopen.mem_nhds h1V, hgt, hlt] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgood
  set a : ℕ → ℝ := fun k => Real.log ‖L (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ with ha_def
  have hdist_pt : ∀ t : ℝ, 0 < t → dist (1 + (t : ℂ) * Complex.I) 1 = t := by
    intro t ht
    have h1 : (1 + (t : ℂ) * Complex.I) - 1 = (t : ℂ) * Complex.I := by ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_I, mul_one]
  have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ k < δ →
      a k + (k : ℝ) * (n : ℝ) * Real.log 2 =
        Real.log ‖g (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ ∧
      Real.log (‖g 1‖ / 2) ≤ Real.log ‖g (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ ∧
      Real.log ‖g (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ ≤ Real.log (2 * ‖g 1‖) := by
    intro k hkδ
    have htpos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hdist : dist (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I) 1 < δ := by
      have hcast : ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := rfl
      rw [hcast, hdist_pt ((1 / 2 : ℝ) ^ k) htpos]
      exact hkδ
    obtain ⟨hwV, hg_low, hg_high⟩ := hδ hdist
    have hw_ne : (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I) ≠ 1 := by
      intro hw
      have hcast : ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := rfl
      have hde := hdist_pt ((1 / 2 : ℝ) ^ k) htpos
      rw [hcast, hw, dist_self] at hde
      exact htpos.ne' hde.symm
    have hw_eq : L (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I) =
        ((1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I) - 1) ^ n *
          g (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I) := by
      have hmem := hVsub ⟨hwV, by simpa using hw_ne⟩
      simp only [Set.mem_setOf_eq, smul_eq_mul] at hmem
      exact hmem
    have hnorm_sub : ‖(1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I) - 1‖ = (1 / 2 : ℝ) ^ k := by
      have h1 : (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I) - 1 =
          ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I := by ring
      have hcast : ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := rfl
      rw [h1, norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos, Complex.norm_I, mul_one]
    have hLnorm : ‖L (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ =
        ((1 / 2 : ℝ) ^ k) ^ n * ‖g (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ := by
      rw [hw_eq, norm_mul, norm_zpow, hnorm_sub]
    have hgpos : 0 < ‖g (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ :=
      lt_trans (half_pos hc) hg_low
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub]
    have hak : a k = -(k : ℝ) * (n : ℝ) * Real.log 2 +
        Real.log ‖g (1 + ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) * Complex.I)‖ := by
      simp only [ha_def]
      rw [hLnorm, Real.log_mul (zpow_pos htpos n).ne' hgpos.ne', Real.log_zpow,
        Real.log_pow, hlog_half]
      ring
    refine ⟨by rw [hak]; ring, ?_, ?_⟩
    · exact Real.log_le_log (half_pos hc) hg_low.le
    · exact Real.log_le_log hgpos hg_high.le
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k → (1 / 2 : ℝ) ^ k < δ := by
    have htend : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact Filter.eventually_atTop.mp (htend.eventually (eventually_lt_nhds hδpos))
  set C0 : ℝ := max |Real.log (‖g 1‖ / 2)| |Real.log (2 * ‖g 1‖)| with hC0_def
  have hC0_nonneg : 0 ≤ C0 :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  set C : ℝ := C0 + Finset.sum (Finset.range K0) (fun k => |a k + (k : ℝ) * (n : ℝ) * Real.log 2|) with hC_def
  have hsum_nonneg : 0 ≤ Finset.sum (Finset.range K0) (fun k => |a k + (k : ℝ) * (n : ℝ) * Real.log 2|) :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hC_nonneg : 0 ≤ C := by
    rw [hC_def]
    linarith [hC0_nonneg, hsum_nonneg]
  have hbound : ∀ k : ℕ, |a k + (k : ℝ) * (n : ℝ) * Real.log 2| ≤ C := by
    intro k
    by_cases hk : K0 ≤ k
    · obtain ⟨heq, hlow, hhigh⟩ := hterm k (hK0 k hk)
      have h1 : |Real.log (‖g 1‖ / 2)| ≤ C0 := le_max_left _ _
      have h2 : |Real.log (2 * ‖g 1‖)| ≤ C0 := le_max_right _ _
      have h3 : |a k + (k : ℝ) * (n : ℝ) * Real.log 2| ≤ C0 := by
        rw [heq]
        apply abs_le.mpr
        constructor
        · linarith [neg_abs_le (Real.log (‖g 1‖ / 2)), h1, hlow]
        · linarith [le_abs_self (Real.log (2 * ‖g 1‖)), h2, hhigh]
      rw [hC_def]
      linarith [h3, hsum_nonneg]
    · have hklt : k < K0 := Nat.lt_of_not_le hk
      have hsingle : |a k + (k : ℝ) * (n : ℝ) * Real.log 2| ≤
          Finset.sum (Finset.range K0) (fun j => |a j + (j : ℝ) * (n : ℝ) * Real.log 2|) :=
        Finset.single_le_sum (f := fun j : ℕ => |a j + (j : ℝ) * (n : ℝ) * Real.log 2|) (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hklt)
      rw [hC_def]
      linarith [hsingle, hC0_nonneg]
  have htri_gen : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := by
    intro x y
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le x, neg_abs_le y, le_abs_self x, le_abs_self y]
  have hsum_bound : ∀ N : ℕ,
      |(Finset.sum (Finset.range N) (fun k => a k)) +
        (n : ℝ) * Real.log 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2)| ≤ C * (N : ℝ) := by
    intro N
    induction N with
    | zero =>
      simp
    | succ N ih =>
      have heq : (Finset.sum (Finset.range (N + 1)) (fun k => a k)) +
            (n : ℝ) * Real.log 2 * (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2) =
          ((Finset.sum (Finset.range N) (fun k => a k)) +
            (n : ℝ) * Real.log 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2)) +
            (a N + (N : ℝ) * (n : ℝ) * Real.log 2) := by
        rw [Finset.sum_range_succ]
        push_cast
        ring
      rw [heq]
      have htri := htri_gen ((Finset.sum (Finset.range N) (fun k => a k)) +
        (n : ℝ) * Real.log 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2))
        (a N + (N : ℝ) * (n : ℝ) * Real.log 2)
      have hcast : C * (((N + 1 : ℕ)) : ℝ) = C * (N : ℝ) + C := by
        push_cast
        ring
      rw [hcast]
      linarith [htri, ih, hbound N]
  have hlim_n : Filter.Tendsto
      (fun N : ℕ => (Finset.sum (Finset.range N) (fun k => a k)) / (N : ℝ) ^ 2)
      Filter.atTop (nhds (-(Real.log 2 / 2) * (n : ℝ))) := by
    have hdiff : Filter.Tendsto
        (fun N : ℕ => (Finset.sum (Finset.range N) (fun k => a k)) / (N : ℝ) ^ 2 -
          (-(Real.log 2 / 2) * (n : ℝ))) Filter.atTop (nhds 0) := by
      apply squeeze_zero_norm' (a := fun N : ℕ =>
        (C + |(n : ℝ) * Real.log 2| / 2) / (N : ℝ))
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by
          exact_mod_cast hN
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        have heq : (Finset.sum (Finset.range N) (fun k => a k)) / (N : ℝ) ^ 2 -
              (-(Real.log 2 / 2) * (n : ℝ)) =
            ((Finset.sum (Finset.range N) (fun k => a k)) +
              (n : ℝ) * Real.log 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2)) / (N : ℝ) ^ 2 +
              ((n : ℝ) * Real.log 2) / (2 * (N : ℝ)) := by
          field_simp
          ring
        rw [heq, Real.norm_eq_abs]
        have htri := htri_gen
          (((Finset.sum (Finset.range N) (fun k => a k)) +
            (n : ℝ) * Real.log 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2)) / (N : ℝ) ^ 2)
          (((n : ℝ) * Real.log 2) / (2 * (N : ℝ)))
        have hfirst : |((Finset.sum (Finset.range N) (fun k => a k)) +
              (n : ℝ) * Real.log 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2)) / (N : ℝ) ^ 2| ≤
            C / (N : ℝ) := by
          rw [abs_div, abs_pow, abs_of_pos hNpos,
            div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
          have he : C / (N : ℝ) * (N : ℝ) ^ 2 = C * (N : ℝ) := by
            rw [pow_two, ← mul_assoc, div_mul_cancel₀ C hNne]
          rw [he]
          exact hsum_bound N
        have hsecond : |((n : ℝ) * Real.log 2) / (2 * (N : ℝ))| =
            (|(n : ℝ) * Real.log 2| / 2) / (N : ℝ) := by
          rw [abs_div, abs_mul,
            abs_of_pos (show (0 : ℝ) < 2 * (N : ℝ) by positivity), div_div]
        have hsplit : (C + |(n : ℝ) * Real.log 2| / 2) / (N : ℝ) =
            C / (N : ℝ) + (|(n : ℝ) * Real.log 2| / 2) / (N : ℝ) := by
          rw [div_eq_iff hNne]
          field_simp
        rw [hsplit]
        linarith [htri, hfirst, le_of_eq hsecond]
      · exact tendsto_const_div_atTop_nhds_zero_nat _
    have hconst : Filter.Tendsto (fun _ : ℕ => (-(Real.log 2 / 2) * (n : ℝ)))
        Filter.atTop (nhds (-(Real.log 2 / 2) * (n : ℝ))) := tendsto_const_nhds
    have h := hdiff.add hconst
    simpa using h
  have hlim_a : Filter.Tendsto
      (fun N : ℕ => (Finset.sum (Finset.range N) (fun k => a k)) / (N : ℝ) ^ 2)
      Filter.atTop (nhds (-(Real.log 2 / 2) *
        (Module.finrank ℤ E.toAffine.Point : ℝ))) := hlim
  have hEqLim : -(Real.log 2 / 2) * (n : ℝ) =
      -(Real.log 2 / 2) * (Module.finrank ℤ E.toAffine.Point : ℝ) :=
    tendsto_nhds_unique hlim_n hlim_a
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfactor_ne : -(Real.log 2 / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hlog2_pos.ne' (by norm_num : (2 : ℝ) ≠ 0))
  have hn_rank_real : (n : ℝ) = (Module.finrank ℤ E.toAffine.Point : ℝ) :=
    mul_left_cancel₀ hfactor_ne hEqLim
  have hn_rank : n = (Module.finrank ℤ E.toAffine.Point : ℤ) := by
    exact_mod_cast hn_rank_real
  rw [horder2, horder, hn_rank]
  exact WithTop.coe_natCast _
