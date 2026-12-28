import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalPartition
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedPartition : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s t r : Set α, s ⊆ t → Disjoint t r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → (M.law + M2.law) s ≠ 0 → (M.law + M2.law) r ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) t) (U : Filter ι) (nhds ((M.law + M2.law) t)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) r) (U : Filter ι) (nhds ((M.law + M2.law) r)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) (t ∪ r)) (U : Filter ι) (nhds ((M.law + M2.law) (t ∪ r))) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))) (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r)))) (((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) ∧ (((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) Set.univ = 1 ∧ (∀ i, ((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r))) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) (t ∪ r) ≠ 0 → ((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r))) Set.univ = 1)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r))⁻¹)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r))⁻¹)) ∧ (M.law + M2.law) t * ((M.law + M2.law) (t ∪ r))⁻¹ + (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r))⁻¹ = 1 ∧ (((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) = ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r))⁻¹) • (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r))⁻¹) • (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)) ∧ (((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) t = (M.law + M2.law) t * ((M.law + M2.law) (t ∪ r))⁻¹ ∧ (((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) r = (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r))⁻¹ ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r))⁻¹) • ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r))⁻¹) • ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r))) (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r))⁻¹) • (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r))⁻¹) • (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r))) ∧ (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹ ≤ 1 ∧ (∀ i, ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s = ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) t)⁻¹) ∧ (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s = (M.law + M2.law) s * ((M.law + M2.law) t)⁻¹ ∧ (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) = ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) s)⁻¹ • (((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).restrict s)) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) = (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) s)⁻¹ • ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).restrict s) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (t ∪ r))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) s * ((M.law + M2.law) (t ∪ r))⁻¹)) ∧ (M.law + M2.law) s * ((M.law + M2.law) (t ∪ r))⁻¹ ≤ 1 ∧ (∀ i, ((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r))) s = ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (t ∪ r))⁻¹) ∧ (((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) s = (M.law + M2.law) s * ((M.law + M2.law) (t ∪ r))⁻¹ ∧ (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) = ((((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r))) s)⁻¹ • (((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r)))).restrict s)) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) = (((((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) s)⁻¹ • ((((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r)))).restrict s) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r))) s)⁻¹ • (((((L i).law + (L2 i).law) (t ∪ r))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r)))).restrict s)) (((((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r))) s)⁻¹ • ((((M.law + M2.law) (t ∪ r))⁻¹ • ((M.law + M2.law).restrict (t ∪ r)))).restrict s) ∧ (M.law + M2.law) s * ((M.law + M2.law) (t ∪ r))⁻¹ = ((M.law + M2.law) s * ((M.law + M2.law) t)⁻¹) * ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r))⁻¹) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (t ∪ r))⁻¹ = (((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) t)⁻¹) * (((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r))⁻¹)))) := by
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
  have hprod : ∀ {a b c : ENNReal}, b ≠ 0 → b ≠ ⊤ →
      a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by
    intro a b c hb hbTop
    have heq : (a * b⁻¹) * (b * c⁻¹) = (a * c⁻¹) * (b * b⁻¹) := by ring
    rw [heq, ENNReal.mul_inv_cancel hb hbTop, mul_one]
  intro s t r hst hdisj hs ht hr hs0 hr0
  have ht0 : (M.law + M2.law) t ≠ 0 :=
    fun h => hs0 (le_antisymm (h ▸ MeasureTheory.measure_mono hst) bot_le)
  have hU : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r) :=
    hCSunion ht hr
  have hsU : s ⊆ t ∪ r := hst.trans Set.subset_union_left
  obtain ⟨hmassT, hmassR, hmassU, -, -, hcondU, hunivU, hunivEachU, -,
    hwT, hwR, -, -, hwSum, -, hmixLim, -, hcondUT, hcondUR, hWLmix⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalPartition data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t r hdisj ht hr ht0 hr0
  obtain ⟨hmassS, -, hcondS, -, -, -, -, -, -, -, -, hratioLe,
    hcondMassEach, hcondMassLim, hchainEach, hchainLim, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s t hst hs ht hs0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hratioU, hratioULe,
    hcondUMassEach, hcondUMassLim, hchainUEach, hchainULim, hWLchainU⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s (t ∪ r) hsU hs hU hs0
  haveI := hfinLim
  refine ⟨hmassS, hmassT, hmassR, hmassU, hcondS, hcondU, hunivU, hunivEachU,
    hwT, hwR, hwSum, hmixLim, hcondUT, hcondUR, hWLmix, hratioLe,
    hcondMassEach, hcondMassLim, hchainEach, hchainLim, hratioU, hratioULe,
    hcondUMassEach, hcondUMassLim, hchainUEach, hchainULim, hWLchainU,
    hprod ht0 (MeasureTheory.measure_ne_top _ _), ?_⟩
  intro i hi
  haveI := hfinSumI i
  exact hprod hi (MeasureTheory.measure_ne_top _ _)
