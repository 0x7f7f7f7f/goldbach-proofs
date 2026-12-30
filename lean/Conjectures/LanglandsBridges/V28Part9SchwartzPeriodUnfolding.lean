import Mathlib

theorem Conjectures.LanglandsBridges.V28Part9SchwartzPeriodUnfolding : (by
  classical
  exact
    ∀ (Y Λ : Type) [AddCommGroup Y] [MeasurableSpace Y] [MeasurableAdd₂ Y]
      [AddGroup Λ] [Countable Λ] (μ : MeasureTheory.Measure Y)
      [MeasureTheory.Measure.IsAddLeftInvariant μ]
      (ι : Λ →+ Y) (D : Set Y) (F φ : Y → ℂ),
      MeasurableSet D → (∀ y, ∃! a, y - ι a ∈ D) →
      MeasureTheory.Integrable (fun y => F y * φ y) μ →
      let P := fun y => ∑' a, F (ι a + y) * φ (ι a + y)
      (∀ᵐ y ∂(μ.restrict D), Summable (fun a => ‖F (ι a + y) * φ (ι a + y)‖)) ∧
      MeasureTheory.Integrable P (μ.restrict D) ∧
      (∫ y in D, P y ∂μ) = ∫ y, F y * φ y ∂μ) := by
  classical
  intro Y Λ _ _ _ _ _ μ _ ι D F φ hD hex hint P
  let G : Y → ℂ := fun y => F y * φ y
  letI act : AddAction Λ Y := AddAction.compHom Y ι
  have hva : ∀ (a : Λ) (y : Y), a +ᵥ y = ι a + y := fun _ _ => rfl
  have i1 : MeasurableConstVAdd Λ Y := ⟨fun a => measurable_const_add (ι a)⟩
  have i2 : MeasureTheory.VAddInvariantMeasure Λ Y μ := ⟨fun a s _ => MeasureTheory.measure_preimage_add μ (ι a) s⟩
  have hfd : MeasureTheory.IsAddFundamentalDomain Λ D μ := by
    refine MeasureTheory.IsAddFundamentalDomain.mk' hD.nullMeasurableSet fun y => ?_
    obtain ⟨a, ha, hu⟩ := hex y
    refine ⟨-a, ?_, fun b hb => ?_⟩
    · change ι (-a) + y ∈ D
      rw [map_neg, neg_add_eq_sub]; exact ha
    · have hb' : ι b + y ∈ D := hb
      have h1 := hu (-b) (by
        change y - ι (-b) ∈ D
        rw [map_neg, sub_neg_eq_add, add_comm]; exact hb')
      rw [← h1, neg_neg]
  have hmeas : ∀ a, MeasureTheory.AEStronglyMeasurable (fun y => G (ι a + y)) (μ.restrict D) := fun a =>
    ((MeasureTheory.measurePreserving_add_left μ (ι a)).integrable_comp_of_integrable hint).aestronglyMeasurable.restrict
  have hlin : ∑' a, ∫⁻ y in D, ‖G (ι a + y)‖ₑ ∂μ ≠ ⊤ := by
    have h1 := hfd.lintegral_eq_tsum'' (fun y => ‖G y‖ₑ)
    have h2 : ∫⁻ y, ‖G y‖ₑ ∂μ ≠ ⊤ := hint.2.ne
    rw [h1] at h2
    exact h2
  have hlin2 : ∫⁻ y in D, ∑' a, ‖G (ι a + y)‖ₑ ∂μ ≠ ⊤ := by
    rw [MeasureTheory.lintegral_tsum fun a => (hmeas a).enorm]; exact hlin
  have hsum : ∀ᵐ y ∂(μ.restrict D), Summable (fun a => ‖G (ι a + y)‖) := by
    filter_upwards [MeasureTheory.ae_lt_top' (AEMeasurable.tsum fun a => (hmeas a).enorm) hlin2] with y hy
    have h1 : Summable fun a => ‖G (ι a + y)‖₊ := ENNReal.tsum_coe_ne_top_iff_summable.mp hy.ne
    exact NNReal.summable_coe.mpr h1
  refine ⟨hsum, ⟨?_, ?_⟩, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset Λ))
      (f := fun s y => ∑ a ∈ s, G (ι a + y)) (fun s => Finset.aestronglyMeasurable_fun_sum s fun a _ => hmeas a) ?_
    filter_upwards [hsum] with y hy
    exact hy.of_norm.hasSum
  · refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun y => ?_) hlin2.lt_top
    exact enorm_tsum_le_tsum_enorm
  · have h1 := MeasureTheory.integral_tsum hmeas hlin
    have h2 := hfd.integral_eq_tsum'' G hint
    exact h1.trans h2.symm
