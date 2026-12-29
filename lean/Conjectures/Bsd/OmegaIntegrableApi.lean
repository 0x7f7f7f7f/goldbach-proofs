import Mathlib

open MeasureTheory Filter Topology Polynomial Asymptotics
open scoped Real

namespace CubicNormEstimate
variable {E : Type} [NontriviallyNormedField E] [NormedAlgebra ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma lowerNear (p : Polynomial E) (a : E)
    (h : p.eval a = 0 → (derivative p).eval a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 a, c * ‖x-a‖ ≤ ‖p.eval x‖ := by
  by_cases ha : p.eval a = 0
  · have hd := h ha
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from ha)
    have hne : q.eval a ≠ 0 := by
      rw [hq, derivative_mul] at hd
      simpa using hd
    have hp : 0 < ‖q.eval a‖ := norm_pos_iff.mpr hne
    refine ⟨‖q.eval a‖ / 2, half_pos hp, ?_⟩
    filter_upwards [(q.continuous.continuousAt.norm.eventually
      (lt_mem_nhds (half_lt_self hp)))] with x hx
    rw [hq, eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_lt hx) (norm_nonneg _)
  · refine ⟨1, one_pos, ?_⟩
    have hh : Continuous (fun x : E => ‖p.eval x‖ - ‖x - a‖) := by fun_prop
    have hp : 0 < ‖p.eval a‖ - ‖a-a‖ := by simpa using norm_pos_iff.mpr ha
    filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    rw [one_mul]
    exact le_of_lt (sub_pos.mp hx)

private lemma nearInt (p : Polynomial E) (f : E → ℝ) (s : ℝ)
    (hs : 0 < s) (hd : s < Module.finrank ℝ E)
    (hm : AEStronglyMeasurable f μ)
    (hf : ∀ x, ‖f x‖ ≤ ‖p.eval x‖ ^ (-s))
    (h : ∀ x, p.eval x = 0 → (derivative p).eval x ≠ 0) :
    LocallyIntegrable f μ := by
  intro a
  obtain ⟨c,hc,H⟩ := lowerNear p a (h a)
  let g : E → ℝ := fun x => c ^ (-s) * ‖x‖ ^ (-s)
  have hg : LocallyIntegrable g μ := by
    apply locallyIntegrable_of_norm_le_rpow (C := c ^ (-s)) (α := s)
      (Module.finrank_pos (R := ℝ) (M := E)) hd
    · exact ae_of_all μ fun x => by dsimp [g]; rw [abs_of_nonneg (by positivity)]
    · exact (show Measurable g by unfold g; fun_prop).aestronglyMeasurable
  obtain ⟨u,hu,hu'⟩ := hg 0
  have hi := ((measurePreserving_sub_right μ a).integrableOn_comp_preimage
    (Homeomorph.subRight a).measurableEmbedding).mpr hu'
  let t := (fun z : E => z-a) ⁻¹' u
  have ht : t ∈ 𝓝 a := (show ContinuousAt (fun z : E => z-a) a by fun_prop).preimage_mem_nhds
    (by simpa using hu)
  obtain ⟨v,hv,ho,ha⟩ := mem_nhds_iff.mp (inter_mem ht H)
  refine ⟨v, ho.mem_nhds ha, ?_⟩
  refine Integrable.mono' (hi.mono_set (fun x hx => (hv hx).1)) hm.restrict ?_
  filter_upwards [ae_restrict_mem ho.measurableSet, ae_restrict_of_ae (μ := μ)
    (show ∀ᵐ x ∂μ, x ≠ a from by simp [ae_iff])] with x hx hxa
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc hpos) (hv hx).2 (neg_nonpos.mpr hs.le)
  rw [Real.mul_rpow hc.le hpos.le] at h1
  exact (hf x).trans h1

private lemma integralCubic (p : Polynomial E) (f : E → ℝ) (s : ℝ)
    (hdeg : p.natDegree = 3)
    (hs : 0 < s) (hd : s < Module.finrank ℝ E) (hu : (Module.finrank ℝ E : ℝ) < 3 * s)
    (hm : AEStronglyMeasurable f μ)
    (hf : ∀ x, ‖f x‖ ≤ ‖p.eval x‖ ^ (-s))
    (h : ∀ x, p.eval x = 0 → (derivative p).eval x ≠ 0) :
    Integrable f μ := by
  have hL := nearInt p f s hs hd hm hf h
  refine hL.integrable_of_isBigO_cocompact ?_
    ((integrable_one_add_norm (E := E) (μ := μ) hu).integrableAtFilter _)
  obtain ⟨c,hc,hb⟩ :=
    (Polynomial.isEquivalent_cobounded_leading_monomial (P := p)).symm.isBigO.exists_pos
  have hp : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr fun e => by simp [e] at hdeg)
  let b := ‖p.leadingCoeff‖ / (8*c)
  have hbpos : 0 < b := by unfold b; positivity
  refine Asymptotics.IsBigO.of_bound (b ^ (-s)) ?_
  have hbound := hb.bound
  rw [Metric.cobounded_eq_cocompact] at hbound
  filter_upwards [hbound, tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)]
    with x hx h1
  simp only [norm_mul, norm_pow, hdeg] at hx
  have hh : b * (1 + ‖x‖)^3 ≤ ‖p.eval x‖ := by
    have hh' : (1 + ‖x‖)^3 ≤ (2*‖x‖)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ b * (2*‖x‖)^3 := mul_le_mul_of_nonneg_left hh' hbpos.le
      _ = ‖p.leadingCoeff‖ * ‖x‖ ^ 3 / c := by unfold b; field_simp; ring
      _ ≤ _ := (div_le_iff₀ hc).mpr (by rwa [mul_comm _ c])
  refine (hf x).trans ((Real.rpow_le_rpow_of_nonpos (by positivity) hh (neg_nonpos.mpr hs.le)).trans ?_)
  rw [Real.mul_rpow hbpos.le (by positivity), ← Real.rpow_natCast (1 + ‖x‖) 3,
    ← Real.rpow_mul (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  norm_num [mul_neg]

private lemma distinctCubic {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (x : K)
    (hx : W.Ψ₂Sq.eval x = 0) : (derivative W.Ψ₂Sq).eval x ≠ 0 := by
  intro he
  simp [WeierstrassCurve.Ψ₂Sq, derivative_mul] at hx he
  have hb : W.b₄ = -6*x^2 - W.b₂*x := by linear_combination he / 2
  rw [hb] at hx
  have hb' : W.b₆ = 8*x^3 + W.b₂*x^2 := by linear_combination hx
  apply W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr (by norm_num))
  simp only [Cubic.discr, WeierstrassCurve.twoTorsionPolynomial, hb, hb']
  ring

end CubicNormEstimate
open CubicNormEstimate

theorem Conjectures.Bsd.OmegaIntegrableApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], letI : ∀ v : NumberField.InfinitePlace K, Decidable v.IsReal := fun v => Classical.propDecidable _; ∀ v : NumberField.InfinitePlace K, if hv : v.IsReal then MeasureTheory.Integrable (fun x : ℝ => (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹) else MeasureTheory.Integrable (fun x : ℂ => ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹)) := by
  intro K _ _ _ E _ v
  split
  next hv =>
    let W := E.map (NumberField.InfinitePlace.embedding_of_isReal hv)
    apply integralCubic W.Ψ₂Sq _ (1/2) (W.natDegree_Ψ₂Sq (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) _ _ (distinctCubic W)
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · intro x
      change ‖(Real.sqrt (W.Ψ₂Sq.eval x))⁻¹‖ ≤ _
      rw [norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_neg (norm_nonneg _)]
      rcases le_total 0 (W.Ψ₂Sq.eval x) with h|h
      · rw [Real.norm_of_nonneg h, Real.sqrt_eq_rpow]
      · rw [Real.sqrt_eq_zero_of_nonpos h, inv_zero]
        positivity
  next hv =>
    let W := E.map v.embedding
    apply integralCubic W.Ψ₂Sq _ 1 (W.natDegree_Ψ₂Sq (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) _ _ (distinctCubic W)
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · intro x
      change ‖‖W.Ψ₂Sq.eval x‖⁻¹‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _), Real.rpow_one]
