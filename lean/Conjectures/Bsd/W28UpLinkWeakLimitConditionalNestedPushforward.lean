import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitOps
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedPushforward : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s t : Set α, s ⊆ t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → (M.law + M2.law) s ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) t) (U : Filter ι) (nhds ((M.law + M2.law) t)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) t)⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) s * ((M.law + M2.law) t)⁻¹)) ∧ (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹ ≤ 1 ∧ (∀ i, ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s = ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) t)⁻¹) ∧ (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s = (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹ ∧ (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) = ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s)⁻¹ • ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).restrict s))) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) = (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ • (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).restrict s)) ∧ ∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g)) (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g)) (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g) ∧ (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) Set.univ = 1 ∧ (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g) Set.univ = 1 ∧ (∀ i, ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) s ≠ 0 → ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) Set.univ = 1)) ∧ (∀ i, ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) t ≠ 0 → ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g) Set.univ = 1)) ∧ (∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) f))) ∧ (∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g) f))) ∧ (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) = ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s)⁻¹ • (((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).restrict s).map g))) ∧ (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) = (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ • ((((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).restrict s).map g)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s)⁻¹ • (((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).restrict s).map g))) (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ • ((((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).restrict s).map g)) ∧ ∀ u : Set β, MeasurableSet u → (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) u = (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s)⁻¹ * (((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).restrict s).map g) u) ∧ (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) u = ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ * ((((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).restrict s).map g) u ∧ (OAI.NumberTheory.BSD.RADCOM.ContinuitySet (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) u → Filter.Tendsto (fun i => ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) u) (U : Filter ι) (nhds ((((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) u))) ∧ (OAI.NumberTheory.BSD.RADCOM.ContinuitySet (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g) u → Filter.Tendsto (fun i => ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g) u) (U : Filter ι) (nhds ((((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g) u))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  intro s t hst hs ht hs0
  have ht0 : (M.law + M2.law) t ≠ 0 :=
    fun h => hs0 (le_antisymm (h ▸ MeasureTheory.measure_mono hst) bot_le)
  obtain ⟨hmassS, hmassT, -, -, -, -, -, -, -, -, hratio, hratioLe,
    hcondMassEach, hcondMassLim, hchainEach, hchainLim, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s t hst hs ht hs0
  obtain ⟨-, -, -, -, -, -, -, -, -, hpushS⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s hs hs0
  obtain ⟨-, -, -, -, -, -, -, -, -, hpushT⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t ht ht0
  refine ⟨hmassS, hmassT, hratio, hratioLe, hcondMassEach, hcondMassLim,
    hchainEach, hchainLim, ?_⟩
  intro β _ _ _ g hg
  obtain ⟨hmapWLS, hunivPS, hunivEachPS, hintPS, -⟩ := hpushS g hg
  obtain ⟨hmapWLT, hunivPT, hunivEachPT, hintPT, -⟩ := hpushT g hg
  have hpushSmul : ∀ {μ : MeasureTheory.Measure α} {a : ENNReal},
      (a • μ).map g = a • (μ.map g) := by
    intro μ a
    ext u hu
    rw [MeasureTheory.Measure.map_apply hg.measurable hu]
    simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.map_apply hg.measurable hu]
  have hpchainEach : ∀ i, ((L i).law + (L2 i).law) s ≠ 0 →
      ((((((L i).law + (L2 i).law) s)⁻¹ •
          (((L i).law + (L2 i).law).restrict s))).map g) =
        ((((((L i).law + (L2 i).law) t)⁻¹ •
            (((L i).law + (L2 i).law).restrict t)) s)⁻¹ •
          (((((((L i).law + (L2 i).law) t)⁻¹ •
              (((L i).law + (L2 i).law).restrict t))).restrict s).map g)) := by
    intro i hi
    rw [hchainEach i hi]
    exact hpushSmul
  have hpchainLim :
      (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) =
        (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ •
          ((((((M.law + M2.law) t)⁻¹ •
              ((M.law + M2.law).restrict t))).restrict s).map g)) := by
    rw [hchainLim]
    exact hpushSmul
  refine ⟨hmapWLS, hmapWLT, hunivPS, hunivPT, hunivEachPS, hunivEachPT,
    hintPS, hintPT, hpchainEach, hpchainLim, ?_, ?_⟩
  · rw [← hpchainLim]
    refine ⟨hmapWLS.finite, ?_⟩
    intro u hu
    apply Filter.Tendsto.congr' _ (hmapWLS.apply hu)
    filter_upwards [hmassS.eventually (isOpen_compl_singleton.mem_nhds hs0)]
      with i hi
    exact congrArg (fun μ : MeasureTheory.Measure β => μ u) (hpchainEach i hi)
  · intro u hu
    refine ⟨?_, ?_, fun hucont => hmapWLS.apply hucont,
      fun hucont => hmapWLT.apply hucont⟩
    · intro i hi
      have happ := congrArg (fun μ : MeasureTheory.Measure β => μ u)
        (hpchainEach i hi)
      simpa only [MeasureTheory.Measure.smul_apply, smul_eq_mul] using happ
    · have happ := congrArg (fun μ : MeasureTheory.Measure β => μ u) hpchainLim
      simpa only [MeasureTheory.Measure.smul_apply, smul_eq_mul] using happ
