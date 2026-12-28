import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitOps
import Conjectures.Bsd.W28UpLinkWeakLimitBounded
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditional : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → (M.law + M2.law) s ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) Set.univ = 1 ∧ (∀ i, ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) Set.univ = 1)) ∧ ∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) f)))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinL, hweak, hhim, hpush, hscalar, hrestrict, hpushInt⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitOps data l m L M hf hOn hcomp hrr hrrM
  obtain ⟨hfinL2, hweak2, hhim2, hpush2, hscalar2, hrestrict2, hpushInt2⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitOps data l m L2 M2 hf2 hOn2 hcomp2 hrr2 hrrM2
  obtain ⟨_, _, _, _, hboundInt⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitBounded data l m L M hf hOn hcomp hrr hrrM
  obtain ⟨_, _, _, _, hboundInt2⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitBounded data l m L2 M2 hf2 hOn2 hcomp2 hrr2 hrrM2
  have hfinM : MeasureTheory.IsFiniteMeasure M.law := hweak.finite
  have hfinM2 : MeasureTheory.IsFiniteMeasure M2.law := hweak2.finite
  have hsplit : ∀ {s : Set α},
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s →
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law s ∧
        OAI.NumberTheory.BSD.RADCOM.ContinuitySet M2.law s := by
    intro s hs
    have hpair : M.law (frontier s) = 0 ∧ M2.law (frontier s) = 0 := by
      simpa using hs.null
    exact ⟨⟨hs.measurableSet, hpair.1⟩, ⟨hs.measurableSet, hpair.2⟩⟩
  have hsum : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      {μ ν : ι → MeasureTheory.Measure γ}
      {μ0 ν0 : MeasureTheory.Measure γ},
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) μ μ0 →
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) ν ν0 →
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι)
        (fun i => μ i + ν i) (μ0 + ν0) := by
    intro γ _ _ μ ν μ0 ν0 hμ hν
    haveI := hμ.finite
    haveI := hν.finite
    refine ⟨inferInstance, ?_⟩
    intro t ht
    have hpair : μ0 (frontier t) = 0 ∧ ν0 (frontier t) = 0 := by
      simpa using ht.null
    show Filter.Tendsto (fun i => μ i t + ν i t) (U : Filter ι)
      (nhds (μ0 t + ν0 t))
    exact Filter.Tendsto.add (hμ.apply ⟨ht.measurableSet, hpair.1⟩)
      (hν.apply ⟨ht.measurableSet, hpair.2⟩)
  have hweakSum := hsum hweak hweak2
  intro s hs hne
  obtain ⟨hs1, hs2⟩ := hsplit hs
  have hmass : Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s)
      (U : Filter ι) (nhds ((M.law + M2.law) s)) := hweakSum.apply hs
  have hfinSum : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := by
    haveI := hfinM
    haveI := hfinM2
    infer_instance
  have hmassFin : (M.law + M2.law) s ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hinv : Filter.Tendsto (fun i => (((L i).law + (L2 i).law) s)⁻¹)
      (U : Filter ι) (nhds (((M.law + M2.law) s)⁻¹)) :=
    Filter.Tendsto.inv hmass
  have hrestrictSum : OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι)
      (fun i => ((L i).law + (L2 i).law).restrict s)
      ((M.law + M2.law).restrict s) := by
    have hres : ∀ μ ν : MeasureTheory.Measure α,
        (μ + ν).restrict s = μ.restrict s + ν.restrict s := by
      intro μ ν
      ext t ht
      simp [MeasureTheory.Measure.restrict_apply ht]
    simp only [hres]
    exact hsum (μ := fun i => (L i).law.restrict s)
      (ν := fun i => (L2 i).law.restrict s) (μ0 := M.law.restrict s)
      (ν0 := M2.law.restrict s) (hrestrict s hs1) (hrestrict2 s hs2)
  have hcond : OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι)
      (fun i => (((L i).law + (L2 i).law) s)⁻¹ •
        (((L i).law + (L2 i).law).restrict s))
      (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_⟩
      rw [MeasureTheory.Measure.smul_apply,
        MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne))
        (MeasureTheory.measure_lt_top _ _)
    · intro t ht
      have ht' : OAI.NumberTheory.BSD.RADCOM.ContinuitySet
          ((M.law + M2.law).restrict s) t := by
        refine ⟨ht.measurableSet, ?_⟩
        have h0 := ht.null
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left
          (ENNReal.inv_ne_zero.mpr hmassFin)
      have htend := ENNReal.Tendsto.mul hinv
        (Or.inl (ENNReal.inv_ne_zero.mpr hmassFin))
        (hrestrictSum.apply ht') (Or.inr (ENNReal.inv_ne_top.mpr hne))
      simpa only [MeasureTheory.Measure.smul_apply, smul_eq_mul] using htend
  have huniv : ∀ {μ : MeasureTheory.Measure α} {a : ENNReal},
      a = μ s → a ≠ 0 → a ≠ ⊤ → (a⁻¹ • μ.restrict s) Set.univ = 1 := by
    intro μ a ha ha0 haTop
    rw [MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul, ← ha]
    exact ENNReal.inv_mul_cancel ha0 haTop
  refine ⟨hmass, hcond, huniv rfl hne hmassFin, ?_, ?_⟩
  · intro i
    have hfinI : MeasureTheory.IsFiniteMeasure ((L i).law + (L2 i).law) := by
      haveI := hfinL i
      haveI := hfinL2 i
      infer_instance
    constructor
    · by_cases hi : ((L i).law + (L2 i).law) s = 0
      · rw [MeasureTheory.Measure.smul_apply,
          MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul, hi]
        simp
      · rw [huniv rfl hi (MeasureTheory.measure_ne_top _ _)]
    · intro hi
      exact huniv rfl hi (MeasureTheory.measure_ne_top _ _)
  · intro f hfcont hboundf
    obtain ⟨C, hC⟩ := hboundf
    have hboundInd : ∀ x : α, |s.indicator f x| ≤ max C 0 := by
      intro x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        exact le_trans (hC x) (le_max_left C 0)
      · rw [Set.indicator_of_notMem hx]
        simp only [abs_zero]
        exact le_max_right C 0
    have hmeasInd : Measurable (s.indicator f) :=
      hfcont.measurable.indicator hs.measurableSet
    have hint1 := hboundInt (s.indicator f) hmeasInd ⟨max C 0, hboundInd⟩
    have hint2 := hboundInt2 (s.indicator f) hmeasInd ⟨max C 0, hboundInd⟩
    have hIntInd : ∀ μ : MeasureTheory.Measure α,
        MeasureTheory.IsFiniteMeasure μ →
        MeasureTheory.Integrable (s.indicator f) μ := by
      intro μ hμ
      haveI := hμ
      exact MeasureTheory.Integrable.of_bound
        hmeasInd.aestronglyMeasurable (max C 0)
        (Filter.Eventually.of_forall hboundInd)
    have heqInt : ∀ i, MeasureTheory.integral
        ((((L i).law + (L2 i).law) s)⁻¹ •
          (((L i).law + (L2 i).law).restrict s)) f =
        (((L i).law + (L2 i).law) s)⁻¹.toReal *
          (MeasureTheory.integral (L i).law (s.indicator f) +
            MeasureTheory.integral (L2 i).law (s.indicator f)) := by
      intro i
      rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
      congr 1
      rw [← MeasureTheory.integral_indicator hs.measurableSet]
      exact MeasureTheory.integral_add_measure (hIntInd _ (hfinL i))
        (hIntInd _ (hfinL2 i))
    have heqIntM : MeasureTheory.integral
        (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) f =
        ((M.law + M2.law) s)⁻¹.toReal *
          (MeasureTheory.integral M.law (s.indicator f) +
            MeasureTheory.integral M2.law (s.indicator f)) := by
      rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
      congr 1
      rw [← MeasureTheory.integral_indicator hs.measurableSet]
      exact MeasureTheory.integral_add_measure (hIntInd _ hfinM)
        (hIntInd _ hfinM2)
    have hinvReal : Filter.Tendsto
        (fun i => (((L i).law + (L2 i).law) s)⁻¹.toReal) (U : Filter ι)
        (nhds ((M.law + M2.law) s)⁻¹.toReal) :=
      ((ENNReal.continuousAt_toReal
        (ENNReal.inv_ne_top.mpr hne)).tendsto).comp hinv
    rw [funext heqInt, heqIntM]
    exact Filter.Tendsto.mul hinvReal (Filter.Tendsto.add hint1 hint2)
