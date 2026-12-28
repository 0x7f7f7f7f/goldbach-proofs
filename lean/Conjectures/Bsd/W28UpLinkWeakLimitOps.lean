import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkLawReal
import Conjectures.Bsd.W28UpLinkWeakLimitBounded
import Conjectures.Bsd.W28UpLinkWeakLimitContinuous
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitOps : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ i, MeasureTheory.IsFiniteMeasure (L i).law) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law) M.law ∧ (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law s → m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law.map g) (M.law.map g)) ∧ (∀ c : NNReal, OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (c : ENNReal) • (L i).law) ((c : ENNReal) • M.law)) ∧ (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law s → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law.restrict s) (M.law.restrict s)) ∧ ∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((L i).law.map g) f) (U : Filter ι) (nhds (MeasureTheory.integral (M.law.map g) f))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M hf hOn hcomp hrr hrrM
  classical
  obtain ⟨hfinL, hweak, hhim, -, hcont, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitContinuous data l m L M hf hOn hcomp hrr hrrM
  have hfinM : MeasureTheory.IsFiniteMeasure M.law := hweak.finite
  refine ⟨hfinL, hweak, hhim, ?_, ?_, ?_, ?_⟩
  · intro β _ _ _ g hg
    refine ⟨⟨?_⟩, ?_⟩
    · rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ]
      exact MeasureTheory.measure_lt_top _ _
    · intro t ht
      have hpre : OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law (g ⁻¹' t) := by
        refine ⟨ht.measurableSet.preimage hg.measurable, ?_⟩
        have hfront : frontier (g ⁻¹' t) ⊆ g ⁻¹' frontier t := by
          intro x hx
          have hx' : x ∈ closure (g ⁻¹' t) ∧ x ∉ interior (g ⁻¹' t) := hx
          constructor
          · have hcl := hx'.1
            rw [mem_closure_iff] at hcl
            rw [mem_closure_iff]
            intro o ho hgo
            obtain ⟨y, hyo, hyt⟩ := hcl (g ⁻¹' o) (ho.preimage hg) hgo
            exact ⟨g y, hyo, hyt⟩
          · intro hgx
            apply hx'.2
            apply interior_maximal (Set.preimage_mono interior_subset)
              (isOpen_interior.preimage hg)
            exact hgx
        apply MeasureTheory.measure_mono_null hfront
        rw [← MeasureTheory.Measure.map_apply hg.measurable
          isClosed_frontier.measurableSet]
        exact ht.null
      have hconv := hweak.apply hpre
      simp only [MeasureTheory.Measure.map_apply hg.measurable ht.measurableSet]
      exact hconv
  · intro c
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (MeasureTheory.measure_lt_top _ _)
    · intro t ht
      by_cases hc : c = 0
      · subst hc
        simp
      · have ht' : OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law t := by
          refine ⟨ht.measurableSet, ?_⟩
          have hnull := ht.null
          simp only [smul_apply, smul_eq_mul] at hnull
          rcases mul_eq_zero.mp hnull with h | h
          · exact absurd (ENNReal.coe_eq_zero.mp h) hc
          · exact h
        simp only [smul_apply, smul_eq_mul]
        exact ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).tendsto
          (M.law t)).comp (hweak.apply ht')
  · intro s hs
    haveI := hfinM
    refine ⟨inferInstance, ?_⟩
    intro t ht
    have hts : OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law (t ∩ s) := by
      refine ⟨ht.measurableSet.inter hs.measurableSet, ?_⟩
      have hsub : frontier (t ∩ s) ⊆ (frontier t ∩ s) ∪ frontier s := by
        intro x hx
        have hx' := frontier_inter_subset t s hx
        rcases hx' with ⟨hxt, hxs⟩ | ⟨hxt, hxs⟩
        · by_cases hxs' : x ∈ s
          · exact Or.inl ⟨hxt, hxs'⟩
          · refine Or.inr ⟨hxs, ?_⟩
            intro hxint
            exact hxs' (interior_subset hxint)
        · exact Or.inr hxs
      apply MeasureTheory.measure_mono_null hsub
      apply MeasureTheory.measure_union_null _ hs.null
      rw [← MeasureTheory.Measure.restrict_apply isClosed_frontier.measurableSet]
      exact ht.null
    have hconv := hweak.apply hts
    simp only [MeasureTheory.Measure.restrict_apply ht.measurableSet]
    exact hconv
  · intro β _ _ _ g hg f hfcont hbound
    have heq : ∀ i, MeasureTheory.integral ((L i).law.map g) f =
        MeasureTheory.integral (L i).law (f ∘ g) := by
      intro i
      exact MeasureTheory.integral_map hg.measurable.aemeasurable
        hfcont.measurable.aestronglyMeasurable
    have heqM : MeasureTheory.integral (M.law.map g) f =
        MeasureTheory.integral M.law (f ∘ g) :=
      MeasureTheory.integral_map hg.measurable.aemeasurable
        hfcont.measurable.aestronglyMeasurable
    rw [funext heq, heqM]
    obtain ⟨C, hC⟩ := hbound
    exact hcont (f ∘ g) (hfcont.comp hg) ⟨C, fun x => hC (g x)⟩
