import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitOps
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitMixture : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ i, MeasureTheory.IsFiniteMeasure ((L i).law + (L2 i).law)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law + (L2 i).law) (M.law + M2.law) ∧ (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im ∧ m.cut (data.cut (fun i => ((L2 i).proj s).im)) = (M2.proj s).im) ∧ (∀ c d : NNReal, OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (c : ENNReal) • (L i).law + (d : ENNReal) • (L2 i).law) ((c : ENNReal) • M.law + (d : ENNReal) • M2.law)) ∧ (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((L i).law + (L2 i).law) f) (U : Filter ι) (nhds (MeasureTheory.integral (M.law + M2.law) f))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((L i).law + (L2 i).law).map g) ((M.law + M2.law).map g)) ∧ ∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((L i).law + (L2 i).law).restrict s) ((M.law + M2.law).restrict s)) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinL, hweak, hhim, hpush, hscalar, hrestrict, hpushInt⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitOps data l m L M hf hOn hcomp hrr hrrM
  obtain ⟨hfinL2, hweak2, hhim2, hpush2, hscalar2, hrestrict2, hpushInt2⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitOps data l m L2 M2 hf2 hOn2 hcomp2 hrr2 hrrM2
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
  refine ⟨?_, hsum hweak hweak2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    haveI := hfinL i
    haveI := hfinL2 i
    infer_instance
  · intro s hs
    obtain ⟨hs1, hs2⟩ := hsplit hs
    exact ⟨hhim s hs1, hhim2 s hs2⟩
  · intro c d
    exact hsum (hscalar c) (hscalar2 d)
  · intro f hfcont hbound
    have hint := hpushInt id continuous_id f hfcont hbound
    have hint2 := hpushInt2 id continuous_id f hfcont hbound
    simp only [MeasureTheory.Measure.map_id] at hint hint2
    obtain ⟨C, hC⟩ := hbound
    have hInt : ∀ i, MeasureTheory.Integrable f (L i).law := by
      intro i
      haveI := hfinL i
      exact MeasureTheory.Integrable.of_bound hfcont.measurable.aestronglyMeasurable
        (max C 0) (Filter.Eventually.of_forall
          (fun x => le_trans (hC x) (le_max_left C 0)))
    have hInt2 : ∀ i, MeasureTheory.Integrable f (L2 i).law := by
      intro i
      haveI := hfinL2 i
      exact MeasureTheory.Integrable.of_bound hfcont.measurable.aestronglyMeasurable
        (max C 0) (Filter.Eventually.of_forall
          (fun x => le_trans (hC x) (le_max_left C 0)))
    have hIntM : MeasureTheory.Integrable f M.law := by
      haveI := hfinM
      exact MeasureTheory.Integrable.of_bound hfcont.measurable.aestronglyMeasurable
        (max C 0) (Filter.Eventually.of_forall
          (fun x => le_trans (hC x) (le_max_left C 0)))
    have hIntM2 : MeasureTheory.Integrable f M2.law := by
      haveI := hfinM2
      exact MeasureTheory.Integrable.of_bound hfcont.measurable.aestronglyMeasurable
        (max C 0) (Filter.Eventually.of_forall
          (fun x => le_trans (hC x) (le_max_left C 0)))
    have heq : ∀ i, MeasureTheory.integral ((L i).law + (L2 i).law) f =
        MeasureTheory.integral (L i).law f +
          MeasureTheory.integral (L2 i).law f := by
      intro i
      exact MeasureTheory.integral_add_measure (hInt i) (hInt2 i)
    have heqM : MeasureTheory.integral (M.law + M2.law) f =
        MeasureTheory.integral M.law f + MeasureTheory.integral M2.law f := by
      exact MeasureTheory.integral_add_measure hIntM hIntM2
    rw [funext heq, heqM]
    exact Filter.Tendsto.add hint hint2
  · intro β _ _ _ g hg
    have hmap : ∀ μ ν : MeasureTheory.Measure α,
        (μ + ν).map g = μ.map g + ν.map g := by
      intro μ ν
      ext t ht
      simp [MeasureTheory.Measure.map_apply hg.measurable ht]
    simp only [hmap]
    exact hsum (μ := fun i => (L i).law.map g)
      (ν := fun i => (L2 i).law.map g) (μ0 := M.law.map g)
      (ν0 := M2.law.map g) (hpush g hg) (hpush2 g hg)
  · intro s hs
    obtain ⟨hs1, hs2⟩ := hsplit hs
    have hres : ∀ μ ν : MeasureTheory.Measure α,
        (μ + ν).restrict s = μ.restrict s + ν.restrict s := by
      intro μ ν
      ext t ht
      simp [MeasureTheory.Measure.restrict_apply ht]
    simp only [hres]
    exact hsum (μ := fun i => (L i).law.restrict s)
      (ν := fun i => (L2 i).law.restrict s) (μ0 := M.law.restrict s)
      (ν0 := M2.law.restrict s) (hrestrict s hs1) (hrestrict2 s hs2)
