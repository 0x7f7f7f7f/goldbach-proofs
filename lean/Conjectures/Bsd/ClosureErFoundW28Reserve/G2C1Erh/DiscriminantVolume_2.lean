import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.DiscriminantVolume_1

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators ENNReal NNReal FourierTransform Pointwise

namespace G2C1Beal55Split

section Covolume
variable (K : Type) [Field K] [NumberField K]

/-- The adelic measure of `adeleFund K` is the product of the archimedean covolume and all
finite-place unit-ball volumes. -/
lemma adeleDx_adeleFund :
    Adele.dx K (adeleFund K) =
      ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) *
        ∏ᶠ w : FinPlace K, (Place.fin w).dx (closedBall 0 1) := by
  have hev_dx : ∀ᶠ w : FinPlace K in cofinite, (Place.fin w).dx (closedBall 0 1) = 1 :=
    Place.eventually_dx
  have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
    Filter.eventually_cofinite.mp hev_dx
  let S0 : Finset (Place K) :=
    (Finset.univ.image Place.inf) ∪ (hfin_bad.toFinset.image Place.fin)
  have hfilter := ((Adele.projective K).eventually.and (eventually_ge_atTop S0)).exists
  obtain ⟨S, hmp, hS0⟩ := hfilter
  have hinf_mem : ∀ w : InfinitePlace K, Place.inf w ∈ S := fun w =>
    hS0 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
  let Fset : Finset (FinPlace K) := S.preimage Place.fin (fun _ _ _ _ h => Place.fin.inj h)
  have hF_iff (w : FinPlace K) : w ∈ Fset ↔ Place.fin w ∈ S :=
    Finset.mem_preimage
  let E : Set (∀ v : S, v.val.Completion) :=
    {y | (fun w : InfinitePlace K => y ⟨Place.inf w, hinf_mem w⟩) ∈ archFund K ∧
      ∀ (w : FinPlace K) (hw : Place.fin w ∈ S), y ⟨Place.fin w, hw⟩ ∈ closedBall (0 : (Place.fin w).Completion) 1}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {y : ∀ v : S, v.val.Completion |
        (fun w : InfinitePlace K => y ⟨Place.inf w, hinf_mem w⟩) ∈ archFund K} :=
      (archFund_measurable K).preimage (measurable_pi_iff.mpr fun w => measurable_pi_apply _)
    have h2 : MeasurableSet {y : ∀ v : S, v.val.Completion |
        ∀ (w : FinPlace K) (hw : Place.fin w ∈ S), y ⟨Place.fin w, hw⟩ ∈ closedBall (0 : (Place.fin w).Completion) 1} := by
      have heq : {y : ∀ v : S, v.val.Completion |
          ∀ (w : FinPlace K) (hw : Place.fin w ∈ S), y ⟨Place.fin w, hw⟩ ∈ closedBall (0 : (Place.fin w).Completion) 1} =
          ⋂ w : Fset, {y : ∀ v : S, v.val.Completion |
            y ⟨Place.fin w.1, (hF_iff w.1).mp w.2⟩ ∈ closedBall (0 : (Place.fin w.1).Completion) 1} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hy w; exact hy w.1 ((hF_iff w.1).mp w.2)
        · intro hy w hw; exact hy (⟨w, (hF_iff w).mpr hw⟩ : Fset)
      rw [heq]
      refine MeasurableSet.iInter fun w => ?_
      exact measurableSet_closedBall.preimage
        (measurable_pi_apply (⟨Place.fin w.1, (hF_iff w.1).mp w.2⟩ : S))
    exact h1.inter h2
  have hpre : RProd.block S ⁻¹' E ∩ RProd.slice (A := fun v : Place K => (v.subring : Set v.Completion)) S =
      adeleFund K := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, E, RProd.block, RProd.slice, adeleFund,
      Set.mem_ofPred_eq, Adele.FinIntegral, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨harch, hfinIn⟩, hfinOut⟩
      refine ⟨harch, fun w => ?_⟩
      by_cases hw : Place.fin w ∈ S
      · exact hfinIn w hw
      · exact (Place.mem_subring_fin w _).mp (hfinOut (Place.fin w) hw)
    · rintro ⟨harch, hfin⟩
      refine ⟨⟨harch, fun w _ => hfin w⟩, fun v hv => ?_⟩
      cases v with
      | inf w => exact (hv (hinf_mem w)).elim
      | fin w => exact (Place.mem_subring_fin w _).mpr (hfin w)
  have hmeas_eq : Adele.dx K (adeleFund K) =
      (Measure.pi fun v : S => v.val.dx) E := by
    rw [← hmp.measure_preimage hE_meas.nullMeasurableSet,
      Measure.restrict_apply (hmp.measurable hE_meas), hpre]
  rw [hmeas_eq]
  let eqvS : (InfinitePlace K ⊕ Fset) ≃ S :=
    { toFun := fun z => match z with
        | .inl w => ⟨Place.inf w, hinf_mem w⟩
        | .inr w => ⟨Place.fin w.1, (hF_iff w.1).mp w.2⟩
      invFun := fun v => match hv : v.val with
        | .inf w => .inl w
        | .fin w => .inr ⟨w, (hF_iff w).mpr (hv ▸ v.2)⟩
      left_inv := fun z => by cases z <;> simp
      right_inv := fun ⟨v, hv⟩ => by cases v <;> simp }
  let cS := MeasurableEquiv.piCongrLeft (fun v : S => v.val.Completion) eqvS
  let eS := MeasurableEquiv.sumPiEquivProdPi (fun z : InfinitePlace K ⊕ Fset => (eqvS z).val.Completion)
  have hmp_cS := MeasureTheory.measurePreserving_piCongrLeft
    (fun v : S => v.val.dx) eqvS
  have hmp_eS := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun z : InfinitePlace K ⊕ Fset => (eqvS z).val.dx)
  have hmp_tot : MeasurePreserving (eS ∘ cS.symm)
      (Measure.pi fun v : S => v.val.dx)
      ((archDx K).prod (Measure.pi fun w : Fset => (Place.fin w.1).dx)) := by
    exact hmp_eS.comp hmp_cS.symm
  let Bfin : Set (∀ w : Fset, (Place.fin w.1).Completion) :=
    Set.univ.pi fun w : Fset => closedBall (0 : (Place.fin w.1).Completion) 1
  have hBfin_meas : MeasurableSet Bfin :=
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hpreE : (eS ∘ cS.symm) ⁻¹' (archFund K ×ˢ Bfin) = E := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Function.comp_apply, Bfin, Set.mem_univ_pi, E,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hf⟩
      refine ⟨ha, fun w hw => hf ⟨w, (hF_iff w).mpr hw⟩⟩
    · rintro ⟨ha, hf⟩
      exact ⟨ha, fun w => hf w.1 ((hF_iff w.1).mp w.2)⟩
  rw [← hpreE, hmp_tot.measure_preimage ((archFund_measurable K).prod hBfin_meas).nullMeasurableSet,
    Measure.prod_prod, archDx_archFund, Measure.pi_pi]
  congr 1
  rw [Finset.prod_coe_sort Fset (fun w => (Place.fin w).dx (closedBall 0 1))]
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
  by_contra hnot
  apply hw
  have hbad : w ∉ hfin_bad.toFinset := fun hmem =>
    hnot ((hF_iff w).mpr (hS0 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem))))
  simpa [hfin_bad] using hbad

/-- The adelic covolume of `K` in `Adele K` for the self-dual measure `Adele.dx K` equals `1`. -/
lemma adeleDx_real_adeleFund_eq_one :
    (Adele.dx K).real (adeleFund K) = 1 := by
  have hvol_lt : Adele.dx K (adeleFund K) < ⊤ := by
    rw [adeleDx_adeleFund]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
      Filter.eventually_cofinite.mp (Place.eventually_dx (K := K))
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_bad.toFinset) (fun w hw => by
      simpa [hfin_bad] using hw)]
    exact ENNReal.prod_lt_top fun w _ => (isCompact_closedBall (0 : (Place.fin w).Completion) 1).measure_lt_top
  let f := (1 : Hecke K).standard
  have hf : Thesis.Test f := (1 : Hecke K).test_standard
  have h1 := Thesis.traceSum_hat (adeleFund_isAddFundamentalDomain K) hvol_lt.ne hf
  have h2 := Thesis.poisson hf
  have hnonneg : ∀ x : K, 0 ≤ (Thesis.tensor f (algebraMap K (Adele K) x)).re := by
    intro x
    have hpt : ∀ v : Place K, 0 ≤ (f v (algebraMap K v.Completion x)).re ∧
        (f v (algebraMap K v.Completion x)).im = 0 := by
      intro v
      cases v with
      | inf w =>
        dsimp only [f]
        by_cases hw : w.IsReal
        · rw [Hecke.standard_real _ hw, Hecke.parityBit_one]
          simp only [Place.Infinity.wave, Wave.G, Wave.H_zero, Wave.gaussian, one_mul,
            Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨by positivity, trivial⟩
        · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
          rw [Hecke.standard_complex _ hc]
          simp only [Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨(Real.exp_pos _).le, trivial⟩
      | fin w =>
        have hu : (1 : Hecke K).Unramified w := Hecke.unramified_one
        simp only [f, Hecke.standard, hu, ite_true, Place.basic_eq_closedBall, indicator]
        split_ifs <;> simp
    have hfin : (Function.mulSupport (fun v : Place K => f v (algebraMap K v.Completion x))).Finite :=
      hf.finite (algebraMap K (Adele K) x)
    rw [Thesis.tensor, finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (fun v hv => by
      simpa using hv)]
    have hprod_re : ∀ (T : Finset (Place K)),
        0 ≤ (∏ v ∈ T, f v (algebraMap K v.Completion x)).re ∧
        (∏ v ∈ T, f v (algebraMap K v.Completion x)).im = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert v T hv ih =>
        rw [Finset.prod_insert hv, Complex.mul_re, Complex.mul_im, (hpt v).2, ih.2]
        exact ⟨by nlinarith [(hpt v).1, ih.1], by ring⟩
    exact (hprod_re _).1
  have h0 : (Thesis.tensor f (algebraMap K (Adele K) 0)).re = 1 := by
    rw [map_zero, Thesis.tensor]
    have hall : ∀ v : Place K, f v 0 = 1 := by
      intro v
      cases v with
      | inf w =>
        dsimp only [f]
        by_cases hw : w.IsReal
        · rw [Hecke.standard_real _ hw, Hecke.parityBit_one]
          simp [Place.Infinity.wave, Wave.G, Wave.H_zero, Wave.gaussian]
        · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
          rw [Hecke.standard_complex _ hc]
          simp
      | fin w =>
        have hu : (1 : Hecke K).Unramified w := Hecke.unramified_one
        simp [f, Hecke.standard, hu, Place.basic_eq_closedBall]
    simp [hall]
  have hre_pos : 0 < (Thesis.traceSum f).re := by
    rw [Thesis.traceSum, Complex.re_tsum hf.summable]
    have hsum_re : Summable (fun x : K => (Thesis.tensor f (algebraMap K (Adele K) x)).re) :=
      Complex.reCLM.summable hf.summable
    have hle : (Thesis.tensor f (algebraMap K (Adele K) 0)).re ≤
        ∑' x : K, (Thesis.tensor f (algebraMap K (Adele K) x)).re :=
      hsum_re.le_tsum 0 fun x _ => hnonneg x
    linarith
  have hne : Thesis.traceSum f ≠ 0 := fun hz => by
    rw [hz, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have heq : ((Adele.dx K).real (adeleFund K) : ℂ) * Thesis.traceSum f = 1 * Thesis.traceSum f := by
    rw [one_mul, ← h1, h2]
  exact_mod_cast mul_right_cancel₀ hne heq

/-- Exact product formula for the local finite-place unit-ball volumes. -/
theorem finDx_prod_eq_inv_sqrt_discr :
    ∏ᶠ w : FinPlace K, (Place.fin w).dx.real (closedBall 0 1) =
      (Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ := by
  have h1 := adeleDx_real_adeleFund_eq_one K
  rw [Measure.real_def, adeleDx_adeleFund, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
  have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
    Filter.eventually_cofinite.mp (Place.eventually_dx (K := K))
  have htoReal : (∏ᶠ w : FinPlace K, (Place.fin w).dx (closedBall 0 1)).toReal =
      ∏ᶠ w : FinPlace K, (Place.fin w).dx.real (closedBall 0 1) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_bad.toFinset) (fun w hw => by
      simpa [hfin_bad] using hw)]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_bad.toFinset) (fun w hw => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h
      exact hw (by dsimp only; rw [Measure.real_def, h, ENNReal.toReal_one]))]
    rw [ENNReal.toReal_prod]
    rfl
  rw [htoReal] at h1
  exact eq_inv_of_mul_eq_one_right h1

end Covolume

section FunctionalEq

variable (K : Type) [Field K] [NumberField K]

/-- Self-duality of `(1 : Hecke K).standard` at every infinite place (real or complex). -/
lemma hat_standard_inf (w : InfinitePlace K) :
    Thesis.hat (1 : Hecke K).standard (Place.inf w) = (1 : Hecke K).standard (Place.inf w) := by
  change (Place.inf w).fourier ((1 : Hecke K).standard (Place.inf w)) = _
  by_cases hw : w.IsReal
  · rw [Hecke.standard_real _ hw, Hecke.parityBit_one,
      Place.Infinity.fourier_wave_small hw (Or.inl rfl)]
    simp
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [Hecke.standard_complex _ hc]
    let g : ℂ → ℂ := fun z => Complex.exp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2)
    have hge : (fun x : (Place.inf w).Completion =>
        (Real.exp (-(2 * Real.pi) * ‖Place.Infinity.equivComplex hc x‖ ^ 2) : ℂ)) =
        fun x => g (Place.Infinity.equivComplex hc x) := by
      funext x
      simp only [g, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [hge, Place.Infinity.fourier_complex hc g]
    funext x
    have hb : (0 : ℝ) < (2 * (Real.pi : ℂ)).re := by
      simp [Real.pi_pos]
    have hfg := fourier_gaussian_innerProductSpace (V := ℂ) hb
      (starRingEnd ℂ (Place.Infinity.equivComplex hc (2 * x)))
    change 2 * 𝓕 g (starRingEnd ℂ (Place.Infinity.equivComplex hc (2 * x))) =
      g (Place.Infinity.equivComplex hc x)
    rw [show 𝓕 g _ = _ from hfg, Complex.finrank_real_complex]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnorm : ‖starRingEnd ℂ (Place.Infinity.equivComplex hc (2 * x))‖ =
        2 * ‖Place.Infinity.equivComplex hc x‖ := by
      rw [Complex.norm_conj, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
    rw [hnorm]
    have hdiv : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = (2 : ℂ)⁻¹ := by
      field_simp [hpi]
    rw [hdiv, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
    simp only [g]
    congr 1
    push_cast
    field_simp [hpi]

/-- At every finite place `w`, the local zeta integral of `hat standard` is
`(dx_w)^(1 - 2s) * localZeta basic`. -/
lemma localZeta_hat_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    (1 : Hecke K).localZeta (Place.fin w) (Thesis.hat (1 : Hecke K).standard (Place.fin w)) s =
      (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s)) *
        (1 : Hecke K).localZeta (Place.fin w) ((1 : Hecke K).standard (Place.fin w)) s := by
  have hu : (1 : Hecke K).Unramified w := Hecke.unramified_one
  have hstd : (1 : Hecke K).standard (Place.fin w) = (Place.fin w).basic := by
    simp [Hecke.standard, hu]
  change (1 : Hecke K).localZeta (Place.fin w) ((Place.fin w).fourier ((1 : Hecke K).standard (Place.fin w))) s = _
  rw [hstd]
  obtain ⟨a, ha⟩ := Place.exists_dual_radius w
  have hfourier : (Place.fin w).fourier (Place.fin w).basic =
      fun x => ((Place.fin w).dx.real (closedBall 0 1) : ℂ) * (Place.fin w).basic ((a⁻¹).val * x) := by
    funext x
    rw [Place.fourier_basic_fin, ha, Units.val_inv_eq_inv_val, Place.basic_scaled]
    simp [indicator]
  rw [hfourier, Hecke.localZeta_mul, Hecke.localZeta_dilate, inv_inv]
  have hmc_pos : 0 < (Place.fin w).moduleCharacter a := (Place.fin w).moduleCharacter_pos a
  have hdx_pos : 0 < (Place.fin w).dx.real (closedBall 0 1) := by
    have h1 := Place.dx_dualBall w
    have hnn : 0 ≤ (Place.fin w).dx.real (closedBall 0 1) := measureReal_nonneg
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul] at h1; norm_num at h1
    · exact hpos
  -- Relate `moduleCharacter a` to `(dx.real (closedBall 0 1))⁻²` via `dx_dualBall`.
  have hscale : (Place.fin w).dx.real (Place.fin w).dualBall =
      (Place.fin w).moduleCharacter a * (Place.fin w).dx.real (closedBall 0 1) := by
    have hdual_img : (Place.fin w).dualBall = a • (closedBall (0 : (Place.fin w).Completion) 1) := by
      rw [ha]
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨a.val⁻¹ * x, ?_, mul_inv_cancel_left₀ a.ne_zero x⟩
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        change ‖a.val * y‖ ≤ ‖a.val‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hy
    rw [hdual_img, Measure.real_def, Place.dx_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hmc_pos.le, Measure.real_def]
  have hmc_eq : (Place.fin w).moduleCharacter a = ((Place.fin w).dx.real (closedBall 0 1)) ^ (-2 : ℝ) := by
    have h1 := Place.dx_dualBall w
    rw [hscale] at h1
    have h2 : (Place.fin w).moduleCharacter a * ((Place.fin w).dx.real (closedBall 0 1)) ^ 2 = 1 := by
      linarith [show (Place.fin w).dx.real (closedBall 0 1) *
          ((Place.fin w).moduleCharacter a * (Place.fin w).dx.real (closedBall 0 1)) =
          (Place.fin w).moduleCharacter a * ((Place.fin w).dx.real (closedBall 0 1)) ^ 2 by ring]
    rw [Real.rpow_neg hdx_pos.le, Real.rpow_two]
    exact eq_inv_of_mul_eq_one_left h2
  have htwist : (1 : Hecke K).localTwist (Place.fin w) s a =
      (((Place.fin w).moduleCharacter a : ℝ) : ℂ) ^ s := by
    rw [Hecke.localTwist_apply]
    simp
  rw [htwist, ← mul_assoc]
  congr 1
  rw [hmc_eq, ← Complex.cpow_mul_ofReal_nonneg hdx_pos.le]
  have h1 : (((Place.fin w).dx.real (closedBall 0 1) : ℂ)) =
      (((Place.fin w).dx.real (closedBall 0 1) : ℂ)) ^ (1 : ℂ) := (Complex.cpow_one _).symm
  conv_lhs => arg 1; rw [h1]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hdx_pos.ne')]
  congr 1
  push_cast
  ring

end FunctionalEq

end G2C1Beal55Split
