import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Small

noncomputable section
open MeasureTheory Filter
namespace Annulus

/- After scaling both factors, take K as the reciprocal of the small coefficient.
   Only the middle range of y can require the exceptional weight. -/
private lemma detector_point {K z y q r : ℝ} (hk : 0 < K) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hq : K^2 ≤ q) (hr : 0 ≤ r) (hb : 1 < q*z → 1 ≤ r) :
    K*z*y ≤ z^2 + y^4 + 1 + K^4*r := by
  have hzy : K*z*y ≤ z^2 + (K*y)^2 := by
    nlinarith [sq_nonneg (z - K*y), sq_nonneg z, sq_nonneg (K*y)]
  have hr' : 0 ≤ K^4*r := by positivity
  rcases le_total K y with h | h
  · have h1 : (K*y)^2 ≤ y^4 := by
      calc
        _ ≤ (y*y)^2 := by gcongr
        _ = _ := by ring
    linarith
  have hsmall : K*y ≤ K^2 := by rw [sq]; gcongr
  by_cases hbad : 1 < q*z
  · have h2 : (K*y)^2 ≤ K^4 := by
      calc
        _ ≤ (K^2)^2 := pow_le_pow_left₀ (by positivity) hsmall _
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_left (hb hbad) (show 0 ≤ K^4 by positivity),
      pow_nonneg hy 4]
  · have h3 : K*z*y ≤ q*z := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hsmall.trans hq) hz
    linarith [sq_nonneg z, pow_nonneg hy 4]

private lemma detector_scaled {j : ℕ} {K r : ℝ} (hk : 0 < K)
    (hj : K^2 ≤ (2 : ℝ)^j) (Z Y : ℂ) (hr : 0 ≤ r)
    (hb : 1 < (2 : ℝ)^(35*j+6*j)*‖Z‖ → 1 ≤ r) :
    K*width j*‖Z * star Y‖ ≤
      width j*‖Z‖^2 + (width j)^2*‖Y‖^4 + 1 + K^4*r := by
  let s := (2 : ℝ)^(40*j)
  have hs : 0 < s := by unfold s; positivity
  have h2 : s^2 = width j := by
    unfold s width
    rw [← pow_mul, show 40*j*2 = 80*j by omega]
  have hq : (2 : ℝ)^j*s = (2 : ℝ)^(35*j+6*j) := by
    unfold s
    rw [← pow_add, show j+40*j = 35*j+6*j by omega]
  have h := detector_point hk (show 0 ≤ s*‖Z‖ by positivity)
    (show 0 ≤ s*‖Y‖ by positivity) hj hr (by rwa [← mul_assoc, hq])
  rw [norm_mul, norm_star, ← h2]
  convert h using 1 <;> ring

private lemma detector_integral {K W T : ℝ} (hT : 0 < T) (hkw : 0 < K*W)
    {Z Y : ℝ → ℂ} (hZ : Continuous Z) (hY : Continuous Y)
    {r : ℝ → ℝ} (hr : IntegrableOn r (Jmid T))
    (hp : ∀ t ∈ Jmid T, K*W*‖Z t * star (Y t)‖ ≤
      W*‖Z t‖^2 + W^2*‖Y t‖^4 + 1 + K^4*r t) :
    K*W*‖∫ t in Jmid T, Z t * star (Y t)‖ ≤
      W*(∫ t in Jmid T, ‖Z t‖^2) + W^2*(∫ t in Jmid T, ‖Y t‖^4) + T +
        K^4*(∫ t in Jmid T, r t) := by
  have hz : IntegrableOn (fun t ↦ W*‖Z t‖^2) (Jmid T) :=
    (show Continuous (fun t ↦ W*‖Z t‖^2) by fun_prop).integrableOn_Icc
  have hy : IntegrableOn (fun t ↦ W^2*‖Y t‖^4) (Jmid T) :=
    (show Continuous (fun t ↦ W^2*‖Y t‖^4) by fun_prop).integrableOn_Icc
  have h1 : IntegrableOn (fun _ ↦ (1 : ℝ)) (Jmid T) := continuous_const.integrableOn_Icc
  have hsum : IntegrableOn (fun t ↦ W*‖Z t‖^2 + W^2*‖Y t‖^4) (Jmid T) := hz.add hy
  have hmain : IntegrableOn (fun t ↦ W*‖Z t‖^2 + W^2*‖Y t‖^4 + 1) (Jmid T) :=
    hsum.add h1
  have herr : IntegrableOn (fun t ↦ K^4*r t) (Jmid T) := Integrable.const_mul hr _
  have hleft : IntegrableOn (fun t ↦ K*W*‖Z t * star (Y t)‖) (Jmid T) :=
    (show Continuous (fun t ↦ K*W*‖Z t * star (Y t)‖) by fun_prop).integrableOn_Icc
  have hvol : (∫ _ in Jmid T, (1 : ℝ)) ≤ T := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Jmid, Real.volume_real_Icc]
    exact max_le (by linarith) hT.le
  calc
    _ ≤ K*W*(∫ t in Jmid T, ‖Z t * star (Y t)‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hkw.le
    _ = ∫ t in Jmid T, K*W*‖Z t * star (Y t)‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t in Jmid T, W*‖Z t‖^2 + W^2*‖Y t‖^4 + 1 + K^4*r t :=
      setIntegral_mono_on hleft (hmain.add herr) measurableSet_Icc hp
    _ ≤ _ := by
      rw [integral_add hmain herr, integral_add hsum h1, integral_add hz hy,
        integral_const_mul, integral_const_mul, integral_const_mul]
      exact add_le_add (add_le_add le_rfl hvol) le_rfl

set_option maxHeartbeats 600000 in
theorem detector (c A D : ℝ) (hc : 0 < c) (ha : 0 < A) (hd : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T →
    ∀ Z Y : ℝ → ℂ, Continuous Z → Continuous Y →
      (∫ t in Jmid T, ‖Z t‖^2) ≤ A * (width j)⁻¹ * T →
      (∫ t in Jmid T, ‖Y t‖^4) ≤ D * ((width j)⁻¹)^2 * T →
      c * (width j)⁻¹ * T ≤ ‖∫ t in Jmid T, Z t * star (Y t)‖ →
      ¬ Rare (Jmid T) (δ*T) ((2 : ℝ)^(35*j+6*j)) Z := by
  let K := (A+D+3)/c
  have hk : 0 < K := by unfold K; positivity
  refine ⟨(K^4)⁻¹, by positivity, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop (K^2))] with j hj
  intro T hT Z Y hZ hY hZ2 hY4 hcorr hrare
  obtain ⟨r, hr, hbad, hmass⟩ := hrare
  have hw : 0 < width j := by unfold width; positivity
  have hint := detector_integral hT (mul_pos hk hw) hZ hY hr
    (fun t ht ↦ detector_scaled hk hj (Z t) (Y t) (hbad t ht).1 (hbad t ht).2)
  have hz : width j * (∫ t in Jmid T, ‖Z t‖^2) ≤ A*T := by
    refine (mul_le_mul_of_nonneg_left hZ2 hw.le).trans (le_of_eq ?_)
    field_simp
  have hy : (width j)^2 * (∫ t in Jmid T, ‖Y t‖^4) ≤ D*T := by
    refine (mul_le_mul_of_nonneg_left hY4 (sq_nonneg _)).trans (le_of_eq ?_)
    field_simp
  have he : K^4 * (∫ t in Jmid T, r t) ≤ T := by
    refine (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ K^4)).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hlo : (A+D+3)*T ≤ K*width j*‖∫ t in Jmid T, Z t * star (Y t)‖ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcorr (mul_pos hk hw).le)
    unfold K
    field_simp
  linarith only [hT, hlo, hint, hz, hy, he]

end Annulus
