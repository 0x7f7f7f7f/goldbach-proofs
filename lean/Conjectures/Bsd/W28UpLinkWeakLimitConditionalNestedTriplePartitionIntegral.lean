import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartition
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionPushforward
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s t r q : Set α, s ⊆ t → Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) s ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ + (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) + (M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ = 1 ∧ (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) f = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) f + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)) f) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)) f ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) f = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) f) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) f)) ∧ Filter.Tendsto (fun i => ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) f))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)).map g) f + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)).map g) f) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)).map g) f ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g) f = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)).map g) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)).map g) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)).map g) f) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f)) ∧ Filter.Tendsto (fun i => ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)).map g) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)).map g) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinSumI, hweakSum, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitMixture data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  have hfinLim : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := hweakSum.finite
  have hCSunion : ∀ {μ : MeasureTheory.Measure α} {s t : Set α},
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ s →
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ t →
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ (s ∪ t) := by
    intro μ s t hs ht
    refine ⟨hs.measurableSet.union ht.measurableSet, ?_⟩
    apply MeasureTheory.measure_mono_null _ (MeasureTheory.measure_union_null hs.null ht.null)
    intro x hx
    have hx1 : x ∈ closure (s ∪ t) := hx.1
    rw [closure_union] at hx1
    rcases hx1 with h | h
    · exact Or.inl ⟨h, fun hint => hx.2 (interior_mono Set.subset_union_left hint)⟩
    · exact Or.inr ⟨h, fun hint => hx.2 (interior_mono Set.subset_union_right hint)⟩
  have hfinSmul : ∀ {γ : Type} [MeasurableSpace γ] (w : ENNReal)
      {μ : MeasureTheory.Measure γ}, w ≠ ⊤ → μ Set.univ ≠ ⊤ →
      MeasureTheory.IsFiniteMeasure (w • μ) := by
    intro γ _ w μ hw hμ
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hw) (lt_top_iff_ne_top.mpr hμ)
  have hfinMap : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {g : α → γ}, Continuous g →
      ∀ {μ : MeasureTheory.Measure α}, MeasureTheory.IsFiniteMeasure μ →
      MeasureTheory.IsFiniteMeasure (μ.map g) := by
    intro γ _ _ _ g hg μ hμ
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
      Set.preimage_univ]
    exact hμ.measure_univ_lt_top
  have hIntBound : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {f : γ → ℝ} {μ : MeasureTheory.Measure γ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      MeasureTheory.IsFiniteMeasure μ → MeasureTheory.Integrable f μ := by
    intro γ _ _ _ f μ hf hbound hfin
    obtain ⟨C, hC⟩ := hbound
    haveI := hfin
    exact MeasureTheory.Integrable.of_bound hf.measurable.aestronglyMeasurable
      (max C 0) (Filter.Eventually.of_forall
        (fun x => le_trans (hC x) (le_max_left C 0)))
  have hIntMix : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μT μR μQ μU : MeasureTheory.Measure γ}
      {wT wR wQ : ENNReal} {f : γ → ℝ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      MeasureTheory.IsFiniteMeasure μT → MeasureTheory.IsFiniteMeasure μR →
      MeasureTheory.IsFiniteMeasure μQ →
      wT ≠ ⊤ → wR ≠ ⊤ → wQ ≠ ⊤ →
      μU = (wT • μT + wR • μR) + wQ • μQ →
      MeasureTheory.integral μU f =
        (wT.toReal * MeasureTheory.integral μT f +
          wR.toReal * MeasureTheory.integral μR f) +
          wQ.toReal * MeasureTheory.integral μQ f := by
    intro γ _ _ _ μT μR μQ μU wT wR wQ f hf hbound hfinT hfinR hfinQ
      hwT hwR hwQ hμU
    have hIntT := hIntBound hf hbound hfinT
    have hIntR := hIntBound hf hbound hfinR
    have hIntQ := hIntBound hf hbound hfinQ
    have hfinST := hfinSmul wT hwT hfinT.measure_univ_lt_top.ne
    have hfinSR := hfinSmul wR hwR hfinR.measure_univ_lt_top.ne
    have hfinSQ := hfinSmul wQ hwQ hfinQ.measure_univ_lt_top.ne
    have hIntST := hIntBound hf hbound hfinST
    have hIntSR := hIntBound hf hbound hfinSR
    have hIntSQ := hIntBound hf hbound hfinSQ
    haveI := hfinST
    haveI := hfinSR
    have hIntAdd : MeasureTheory.Integrable f (wT • μT + wR • μR) :=
      hIntBound hf hbound inferInstance
    rw [hμU, MeasureTheory.integral_add_measure hIntAdd hIntSQ,
      MeasureTheory.integral_add_measure hIntST hIntSR,
      MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure]
    simp only [smul_eq_mul]
  intro s t r q hst hdtr hdtq hdrq hs ht hr hq hs0 hr0 hq0
  have ht0 : (M.law + M2.law) t ≠ 0 :=
    fun h => hs0 (le_antisymm (h ▸ MeasureTheory.measure_mono hst) bot_le)
  have hUcs : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law)
      (t ∪ r ∪ q) := hCSunion (hCSunion ht hr) hq
  have htU : t ⊆ t ∪ r ∪ q := Set.subset_union_left.trans Set.subset_union_left
  have hU0 : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 :=
    fun h => ht0 (le_antisymm (h ▸ MeasureTheory.measure_mono htU) bot_le)
  obtain ⟨hmassS, hwT, hwR, hwQ, hwSum, hratioU, -, -, -, -, -, -, -,
      hmixLim, hmixEach, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartition
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      s t r q hst hdtr hdtq hdrq hs ht hr hq hs0 hr0 hq0
  obtain ⟨-, -, -, -, -, -, -, hβall⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionPushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      s t r q hst hdtr hdtq hdrq hs ht hr hq hs0 hr0 hq0
  obtain ⟨-, -, hunivT, hunivEachT, hintT⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t ht ht0
  obtain ⟨-, -, hunivR, hunivEachR, hintR⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 r hr hr0
  obtain ⟨-, -, hunivQ, hunivEachQ, hintQ⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 q hq hq0
  obtain ⟨-, -, -, -, hintU⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 (t ∪ r ∪ q) hUcs hU0
  obtain ⟨-, -, -, -, -, -, -, -, -, hβintT⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t ht ht0
  obtain ⟨-, -, -, -, -, -, -, -, -, hβintR⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      r hr hr0
  obtain ⟨-, -, -, -, -, -, -, -, -, hβintQ⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      q hq hq0
  obtain ⟨-, -, -, -, -, -, -, -, -, hβintU⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      (t ∪ r ∪ q) hUcs hU0
  haveI := hfinLim
  have hwTfin : (M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _)
      (ENNReal.inv_ne_top.mpr hU0)
  have hwRfin : (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _)
      (ENNReal.inv_ne_top.mpr hU0)
  have hwQfin : (M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _)
      (ENNReal.inv_ne_top.mpr hU0)
  have hfinCondT : MeasureTheory.IsFiniteMeasure
      (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) :=
    ⟨by rw [hunivT]; exact ENNReal.one_lt_top⟩
  have hfinCondR : MeasureTheory.IsFiniteMeasure
      (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)) :=
    ⟨by rw [hunivR]; exact ENNReal.one_lt_top⟩
  have hfinCondQ : MeasureTheory.IsFiniteMeasure
      (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)) :=
    ⟨by rw [hunivQ]; exact ENNReal.one_lt_top⟩
  have hfinCondEachT : ∀ i, MeasureTheory.IsFiniteMeasure
      ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) :=
    fun i => ⟨lt_of_le_of_lt (hunivEachT i).1 ENNReal.one_lt_top⟩
  have hfinCondEachR : ∀ i, MeasureTheory.IsFiniteMeasure
      ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)) :=
    fun i => ⟨lt_of_le_of_lt (hunivEachR i).1 ENNReal.one_lt_top⟩
  have hfinCondEachQ : ∀ i, MeasureTheory.IsFiniteMeasure
      ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) :=
    fun i => ⟨lt_of_le_of_lt (hunivEachQ i).1 ENNReal.one_lt_top⟩
  have hwfinEach : ∀ i, ((L i).law + (L2 i).law) t ≠ 0 →
      ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ ≠ ⊤ ∧
      ((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ ≠ ⊤ ∧
      ((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ ≠ ⊤ := by
    intro i hit
    haveI := hfinSumI i
    have hUi0 : ((L i).law + (L2 i).law) (t ∪ r ∪ q) ≠ 0 :=
      fun h => hit (le_antisymm (h ▸ MeasureTheory.measure_mono htU) bot_le)
    exact ⟨ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _)
        (ENNReal.inv_ne_top.mpr hUi0),
      ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _)
        (ENNReal.inv_ne_top.mpr hUi0),
      ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _)
        (ENNReal.inv_ne_top.mpr hUi0)⟩
  have hwTreal : Filter.Tendsto
      (fun i => (((L i).law + (L2 i).law) t *
        (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal) (U : Filter ι)
      (nhds ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) :=
    ((ENNReal.continuousAt_toReal hwTfin).tendsto).comp hwT
  have hwRreal : Filter.Tendsto
      (fun i => (((L i).law + (L2 i).law) r *
        (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal) (U : Filter ι)
      (nhds ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) :=
    ((ENNReal.continuousAt_toReal hwRfin).tendsto).comp hwR
  have hwQreal : Filter.Tendsto
      (fun i => (((L i).law + (L2 i).law) q *
        (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal) (U : Filter ι)
      (nhds ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) :=
    ((ENNReal.continuousAt_toReal hwQfin).tendsto).comp hwQ
  have hα : (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) f = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) f + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)) f) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)) f ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) f = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) f) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) f)) ∧ Filter.Tendsto (fun i => ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) f))) := by
    intro f hf hbound
    have hEqLim := hIntMix hf hbound hfinCondT hfinCondR hfinCondQ
      hwTfin hwRfin hwQfin hmixLim
    have hEqEach : ∀ i, ((L i).law + (L2 i).law) t ≠ 0 →
        ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 →
        MeasureTheory.integral
          ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ •
            (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) f =
          ((((L i).law + (L2 i).law) t *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              ((((L i).law + (L2 i).law) t)⁻¹ •
                (((L i).law + (L2 i).law).restrict t)) f +
            (((L i).law + (L2 i).law) r *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              ((((L i).law + (L2 i).law) r)⁻¹ •
                (((L i).law + (L2 i).law).restrict r)) f) +
            (((L i).law + (L2 i).law) q *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              ((((L i).law + (L2 i).law) q)⁻¹ •
                (((L i).law + (L2 i).law).restrict q)) f := by
      intro i hit hir hiq
      obtain ⟨hw1, hw2, hw3⟩ := hwfinEach i hit
      exact hIntMix hf hbound (hfinCondEachT i) (hfinCondEachR i)
        (hfinCondEachQ i) hw1 hw2 hw3 (hmixEach i hit hir hiq).1
    have hTendW : Filter.Tendsto
        (fun i => ((((L i).law + (L2 i).law) t *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              ((((L i).law + (L2 i).law) t)⁻¹ •
                (((L i).law + (L2 i).law).restrict t)) f +
            (((L i).law + (L2 i).law) r *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              ((((L i).law + (L2 i).law) r)⁻¹ •
                (((L i).law + (L2 i).law).restrict r)) f) +
            (((L i).law + (L2 i).law) q *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              ((((L i).law + (L2 i).law) q)⁻¹ •
                (((L i).law + (L2 i).law).restrict q)) f) (U : Filter ι)
        (nhds (MeasureTheory.integral
          (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
            ((M.law + M2.law).restrict (t ∪ r ∪ q))) f)) := by
      rw [hEqLim]
      exact Filter.Tendsto.add
        (Filter.Tendsto.add (Filter.Tendsto.mul hwTreal (hintT f hf hbound))
          (Filter.Tendsto.mul hwRreal (hintR f hf hbound)))
        (Filter.Tendsto.mul hwQreal (hintQ f hf hbound))
    exact ⟨hEqLim, hEqEach, hintU f hf hbound, hTendW⟩
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)).map g) f + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)).map g) f) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)).map g) f ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g) f = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)).map g) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)).map g) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)).map g) f) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f)) ∧ Filter.Tendsto (fun i => ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)).map g) f + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)).map g) f) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f))) := by
    intro β _ _ _ g hg f hf hbound
    obtain ⟨-, -, -, hmixMapLim, hmixMapEach, -, -, -⟩ := hβall g hg
    have hEqLim := hIntMix hf hbound (hfinMap hg hfinCondT)
      (hfinMap hg hfinCondR) (hfinMap hg hfinCondQ)
      hwTfin hwRfin hwQfin hmixMapLim
    have hEqEach : ∀ i, ((L i).law + (L2 i).law) t ≠ 0 →
        ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 →
        MeasureTheory.integral
          (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ •
            (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g) f =
          ((((L i).law + (L2 i).law) t *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              (((((L i).law + (L2 i).law) t)⁻¹ •
                (((L i).law + (L2 i).law).restrict t)).map g) f +
            (((L i).law + (L2 i).law) r *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              (((((L i).law + (L2 i).law) r)⁻¹ •
                (((L i).law + (L2 i).law).restrict r)).map g) f) +
            (((L i).law + (L2 i).law) q *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              (((((L i).law + (L2 i).law) q)⁻¹ •
                (((L i).law + (L2 i).law).restrict q)).map g) f := by
      intro i hit hir hiq
      obtain ⟨hw1, hw2, hw3⟩ := hwfinEach i hit
      exact hIntMix hf hbound (hfinMap hg (hfinCondEachT i))
        (hfinMap hg (hfinCondEachR i)) (hfinMap hg (hfinCondEachQ i))
        hw1 hw2 hw3 (hmixMapEach i hit hir hiq).1
    have hTendW : Filter.Tendsto
        (fun i => ((((L i).law + (L2 i).law) t *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              (((((L i).law + (L2 i).law) t)⁻¹ •
                (((L i).law + (L2 i).law).restrict t)).map g) f +
            (((L i).law + (L2 i).law) r *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              (((((L i).law + (L2 i).law) r)⁻¹ •
                (((L i).law + (L2 i).law).restrict r)).map g) f) +
            (((L i).law + (L2 i).law) q *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal *
            MeasureTheory.integral
              (((((L i).law + (L2 i).law) q)⁻¹ •
                (((L i).law + (L2 i).law).restrict q)).map g) f) (U : Filter ι)
        (nhds (MeasureTheory.integral
          ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
            ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f)) := by
      rw [hEqLim]
      exact Filter.Tendsto.add
        (Filter.Tendsto.add
          (Filter.Tendsto.mul hwTreal ((hβintT g hg).2.2.2.1 f hf hbound))
          (Filter.Tendsto.mul hwRreal ((hβintR g hg).2.2.2.1 f hf hbound)))
        (Filter.Tendsto.mul hwQreal ((hβintQ g hg).2.2.2.1 f hf hbound))
    exact ⟨hEqLim, hEqEach, (hβintU g hg).2.2.2.1 f hf hbound, hTendW⟩
  exact ⟨hmassS, hwSum, hα, hβ⟩
