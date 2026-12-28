import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitOps
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s t : Set α, s ⊆ t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → (M.law + M2.law) s ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) t) (U : Filter ι) (nhds ((M.law + M2.law) t)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))) (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))) (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) Set.univ = 1 ∧ (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) Set.univ = 1 ∧ (∀ i, ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) Set.univ = 1)) ∧ (∀ i, ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) t ≠ 0 → ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) Set.univ = 1)) ∧ (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) f))) ∧ (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) f))) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) t)⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) s * ((M.law + M2.law) t)⁻¹)) ∧ (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹ ≤ 1 ∧ (∀ i, ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s = ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) t)⁻¹) ∧ (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s = (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹ ∧ (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) = (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s)⁻¹ • (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).restrict s) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) = ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ • ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).restrict s ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s)⁻¹ • (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).restrict s) (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ • ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).restrict s))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinSumI, hweakSum, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitMixture data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  have hfinLim : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := hweakSum.finite
  have hcondMass : ∀ {μ : MeasureTheory.Measure α} {s t : Set α},
      s ⊆ t → MeasurableSet s →
      (((μ t)⁻¹ • (μ.restrict t)) s) = μ s * (μ t)⁻¹ := by
    intro μ s t hst hs
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply hs,
      Set.inter_eq_left.mpr hst, smul_eq_mul, mul_comm]
  have hchain : ∀ {μ : MeasureTheory.Measure α} {s t : Set α},
      s ⊆ t → MeasurableSet s → μ s ≠ 0 → μ s ≠ ⊤ → μ t ≠ ⊤ →
      ((μ s)⁻¹ • (μ.restrict s)) =
        ((((μ t)⁻¹ • (μ.restrict t)) s)⁻¹ • (((μ t)⁻¹ • (μ.restrict t)).restrict s)) := by
    intro μ s t hst hs hs0 hsTop htTop
    have ht0 : μ t ≠ 0 := fun h => hs0 (le_antisymm (h ▸ MeasureTheory.measure_mono hst) bot_le)
    ext u hu
    have hset : u ∩ s ∩ t = u ∩ s := by
      ext x
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨hxu, hxs⟩, -⟩
        exact ⟨hxu, hxs⟩
      · rintro ⟨hxu, hxs⟩
        exact ⟨⟨hxu, hxs⟩, hst hxs⟩
    rw [hcondMass hst hs]
    simp only [MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.restrict_apply hu,
      MeasureTheory.Measure.restrict_apply (hu.inter hs), smul_eq_mul, hset]
    have hinv : (μ s * (μ t)⁻¹)⁻¹ = μ t * (μ s)⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl hs0) (Or.inl hsTop), inv_inv, mul_comm ((μ s)⁻¹) (μ t)]
    rw [hinv]
    have heq : μ t * (μ s)⁻¹ * ((μ t)⁻¹ * μ (u ∩ s)) =
        (μ t * (μ t)⁻¹) * ((μ s)⁻¹ * μ (u ∩ s)) := by ring
    rw [heq, ENNReal.mul_inv_cancel ht0 htTop, one_mul]
  intro s t hst hs ht hne
  have hneT : (M.law + M2.law) t ≠ 0 :=
    fun h => hne (le_antisymm (h ▸ MeasureTheory.measure_mono hst) bot_le)
  obtain ⟨hmassS, hcondS, hunivS, hunivEachS, hintS⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s hs hne
  obtain ⟨hmassT, hcondT, hunivT, hunivEachT, hintT⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t ht hneT
  haveI := hfinLim
  have hratio : Filter.Tendsto
      (fun i => ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) t)⁻¹)
      (U : Filter ι) (nhds ((M.law + M2.law) s * ((M.law + M2.law) t)⁻¹)) :=
    ENNReal.Tendsto.mul hmassS (Or.inl hne) (Filter.Tendsto.inv hmassT)
      (Or.inl (ENNReal.inv_ne_zero.mpr (MeasureTheory.measure_ne_top _ _)))
  have hratioLe : (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹ ≤ 1 := by
    calc (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹
        ≤ (M.law + M2.law) t * ((M.law + M2.law) t)⁻¹ := by
          first | gcongr | exact ENNReal.mul_mono (MeasureTheory.measure_mono hst) le_rfl
      _ = 1 := ENNReal.mul_inv_cancel hneT (MeasureTheory.measure_ne_top _ _)
  have hchainLim := hchain hst hs.measurableSet hne
    (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)
  have hev : ∀ᶠ i in (U : Filter ι), ((L i).law + (L2 i).law) s ≠ 0 :=
    hmassS.eventually (isOpen_compl_singleton.mem_nhds hne)
  refine ⟨hmassS, hmassT, hcondS, hcondT, hunivS, hunivT, hunivEachS, hunivEachT,
    hintS, hintT, hratio, hratioLe, fun i => hcondMass hst hs.measurableSet,
    hcondMass hst hs.measurableSet, ?_, hchainLim, ?_⟩
  · intro i hi
    haveI := hfinSumI i
    exact hchain hst hs.measurableSet hi (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)
  · rw [← hchainLim]
    refine ⟨hcondS.finite, ?_⟩
    intro u hu
    apply Filter.Tendsto.congr' _ (hcondS.apply hu)
    filter_upwards [hev] with i hi
    haveI := hfinSumI i
    exact congrArg (fun μ : MeasureTheory.Measure α => μ u)
      (hchain hst hs.measurableSet hi (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_ne_top _ _))
