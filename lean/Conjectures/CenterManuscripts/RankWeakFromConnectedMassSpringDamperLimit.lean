import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedMassSpringDamperLimit : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => ‖L (1 + ((2 * r : ℝ) : ℂ))‖ / (2 * Real.sqrt (‖L (1 + ((r : ℝ) : ℂ))‖ * ‖L (1 + ((3 * r : ℝ) : ℂ))‖))) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point) / (2 * Real.sqrt ((3 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point))))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero,
    hLagree, hLne, hLana, hcorr, L', hL'mero, hL'agree⟩ := h E
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    obtain ⟨w, hw1, hw2⟩ :=
      (hLne.and (hzero.filter_mono nhdsWithin_le_nhds)).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hgana, hg1, hLg⟩ :=
    hLana.analyticOrderAt_eq_natCast.mp hn.symm
  let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let A := fun (a r : ℝ) => ‖L (1 + ((a * r : ℝ) : ℂ))‖
  have ht (a : ℝ) (ha : 0 < a) :
      Filter.Tendsto (fun r => A a r / r ^ n) F (nhds (a ^ n * ‖g 1‖)) := by
    have hc : Filter.Tendsto (fun r : ℝ => 1 + ((a * r : ℝ) : ℂ)) F (nhds 1) := by
      have hc' : Continuous (fun r : ℝ => 1 + ((a * r : ℝ) : ℂ)) := by fun_prop
      simpa using ((hc'.tendsto 0).mono_left (show F ≤ nhds 0 from nhdsWithin_le_nhds))
    apply ((tendsto_const_nhds (x := a ^ n)).mul (hgana.continuousAt.tendsto.comp hc).norm).congr'
    filter_upwards [hc.eventually hLg, show ∀ᶠ r in F, 0 < r from self_mem_nhdsWithin] with r hr hp
    change L (1 + ((a * r : ℝ) : ℂ)) = (1 + ((a * r : ℝ) : ℂ) - 1)^n • g _ at hr
    unfold A
    rw [hr, add_sub_cancel_left, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos ha hp), mul_pow, eq_div_iff (pow_ne_zero n hp.ne')]
    simp only [Function.comp_apply]
    ring
  let D := fun m : ℕ => (2 : ℝ)^m / (2 * Real.sqrt ((3 : ℝ)^m))
  have hmono : StrictMono D := by
    apply strictMono_nat_of_lt_succ
    intro m
    unfold D
    rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ, pow_succ,
      Real.sqrt_mul (by positivity)]
    have hl : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have he := mul_lt_mul_of_pos_left hl
      (show 0 < (2 : ℝ)^m * (2 * Real.sqrt ((3 : ℝ)^m)) by positivity)
    linarith only [he]
  have hp := norm_pos_iff.mpr hg1
  have he := (ht 2 (by norm_num)).div
    (((ht 1 one_pos).mul (ht 3 (by norm_num))).sqrt.const_mul 2) (by positivity)
  have hd : Filter.Tendsto (fun r : ℝ => A 2 r / (2 * Real.sqrt (A 1 r * A 3 r)))
      F (nhds (D n)) := by
    rw [one_pow,one_mul,
      show ‖g 1‖ * ((3 : ℝ)^n * ‖g 1‖) = (3 : ℝ)^n * ‖g 1‖^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq hp.le,← mul_assoc,
      mul_div_mul_right _ _ hp.ne'] at he
    apply he.congr'
    filter_upwards [show ∀ᶠ r in F, 0 < r from self_mem_nhdsWithin] with r hr
    change A 2 r / r^n / (2 * Real.sqrt (A 1 r / r^n * (A 3 r / r^n))) = _
    rw [div_mul_div_comm,← sq,Real.sqrt_div (by unfold A; positivity),
      Real.sqrt_sq (pow_pos hr n).le,← mul_div_assoc]
    exact div_div_div_cancel_right₀ (pow_ne_zero n hr.ne') _ _
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    apply hmono.injective
    apply tendsto_nhds_unique hd
    simpa only [A, one_mul, F, D] using hcorr
  have hdiff_mero : MeromorphicOn (L - L') U :=
    hLmero.sub hL'mero.meromorphicOn
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_event : ∀ᶠ z : ℂ in nhds s0, 3 / 2 < z.re :=
      (Complex.continuous_re.tendsto s0).eventually
        (eventually_gt_nhds hs0re)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hUopen.mem_nhds hs0U),
      hre_event.filter_mono nhdsWithin_le_nhds] with z hzU hzre
    simp [Pi.sub_apply, hLagree z hzU hzre, hL'agree z hzre]
  have htop_1 : meromorphicOrderAt (L - L') 1 = ⊤ :=
    hdiff_mero.meromorphicOrderAt_eq_top_of_isPreconnected
      hUconn hs0U h1U htop_s0
  have heq_punct : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L' := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop_1] with z hz
    have hz' : L z - L' z = 0 := by simpa [Pi.sub_apply] using hz
    exact sub_eq_zero.mp hz'
  refine ⟨L', ⟨hL'mero, hL'agree⟩, ?_⟩
  rw [← meromorphicOrderAt_congr heq_punct,
    hLana.meromorphicOrderAt_eq, ← hn]
  simp [hnr]
