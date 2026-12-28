import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalPushforwardPartition
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionPushforward
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionJoint : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s t r q : Set α, s ⊆ t → Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) s ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹)) ∧ ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ + (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) + (M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ = 1 ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) s * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹)) ∧ (M.law + M2.law) s * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ = ((M.law + M2.law) s * ((M.law + M2.law) t)⁻¹) * ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))) (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))) (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)))) (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) ∧ (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) Set.univ = 1 ∧ (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) • ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) • ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) • ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) ∧ (((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ + ((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) + ((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ = 1) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) = (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) s)⁻¹ • ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).restrict s)) ∧ (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) s = (M.law + M2.law) s * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g)) ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g)) ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) ∧ (∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) f))) ∧ ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)).map g) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • ((((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)).map g)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • ((((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)).map g) ∧ ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) = (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) s)⁻¹ • (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).restrict s).map g))))) := by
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
  have hcoeff : ∀ {a b c : ENNReal}, b ≠ 0 → b ≠ ⊤ →
      (b * c⁻¹) * (a * b⁻¹) = a * c⁻¹ := by
    intro a b c hb hbTop
    rw [mul_comm]
    exact (hprod hb hbTop).symm
  have hmapId : ∀ μ : MeasureTheory.Measure α, μ.map id = μ := by
    intro μ
    ext u hu
    rw [MeasureTheory.Measure.map_apply measurable_id hu]
    simp
  intro s t r q hst hdtr hdtq hdrq hs ht hr hq hs0 hr0 hq0
  have ht0 : (M.law + M2.law) t ≠ 0 :=
    fun h => hs0 (le_antisymm (h ▸ MeasureTheory.measure_mono hst) bot_le)
  have hA : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r) :=
    hCSunion ht hr
  have hUcs : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r ∪ q) :=
    hCSunion hA hq
  have hdisjAq : Disjoint (t ∪ r) q := by
    rw [Set.disjoint_union_left]
    exact ⟨hdtq, hdrq⟩
  have hmassA0 : (M.law + M2.law) (t ∪ r) ≠ 0 :=
    fun h => ht0 (le_antisymm (h ▸ MeasureTheory.measure_mono Set.subset_union_left) bot_le)
  have hsU : s ⊆ t ∪ r ∪ q :=
    (hst.trans Set.subset_union_left).trans Set.subset_union_left
  have htU : t ⊆ t ∪ r ∪ q := Set.subset_union_left.trans Set.subset_union_left
  have hrU : r ⊆ t ∪ r ∪ q := Set.subset_union_right.trans Set.subset_union_left
  have hqU : q ⊆ t ∪ r ∪ q := Set.subset_union_right
  obtain ⟨hmassT, hmassR, -, -, -, -, -, -, -, -, hmixTR, hpushTR⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalPushforwardPartition data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t r hdtr ht hr ht0 hr0
  obtain ⟨-, hmassQ, -, hWLcondU, hunivU, -, -, -, -, hwSumAq, hmixAq, hpushAq⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalPushforwardPartition data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 (t ∪ r) q hdisjAq hA hq hmassA0 hq0
  obtain ⟨hmassS, -, hWLs, -, -, -, -, -, -, -, hratioU, -, -, hcondUs, hchainEach,
      hchainLim, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s (t ∪ r ∪ q) hsU hs hUcs hs0
  obtain ⟨-, -, hWLt, -, -, -, -, -, -, -, hwT, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t (t ∪ r ∪ q) htU ht hUcs ht0
  obtain ⟨-, -, hWLr, -, -, -, -, -, -, -, hwR, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 r (t ∪ r ∪ q) hrU hr hUcs hr0
  obtain ⟨-, -, hWLq, -, -, -, -, -, -, -, hwQ, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNested data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 q (t ∪ r ∪ q) hqU hq hUcs hq0
  haveI := hfinLim
  have hwSum : ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ +
      (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) +
      (M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ = 1 := by
    have hmassAeq : (M.law + M2.law) (t ∪ r) =
        (M.law + M2.law) t + (M.law + M2.law) r :=
      MeasureTheory.measure_union hdtr hr.measurableSet
    have heq : (M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ +
        (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ =
        (M.law + M2.law) (t ∪ r) * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ := by
      rw [hmassAeq]
      ring
    rw [heq]
    exact hwSumAq
  have hmixLim : (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
        ((M.law + M2.law).restrict (t ∪ r ∪ q))) =
      (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) •
        (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) +
      ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) •
        (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r))) +
      ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) •
        (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)) := by
    have htermT : (((M.law + M2.law) (t ∪ r) * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) •
          (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r))⁻¹) •
            (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)))) =
        ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) •
          (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) := by
      rw [smul_smul, hcoeff (a := (M.law + M2.law) t)
        (c := (M.law + M2.law) (t ∪ r ∪ q)) hmassA0
        (MeasureTheory.measure_ne_top _ _)]
    have htermR : (((M.law + M2.law) (t ∪ r) * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) •
          (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r))⁻¹) •
            (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)))) =
        ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) •
          (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)) := by
      rw [smul_smul, hcoeff (a := (M.law + M2.law) r)
        (c := (M.law + M2.law) (t ∪ r ∪ q)) hmassA0
        (MeasureTheory.measure_ne_top _ _)]
    rw [hmixAq, hmixTR, smul_add, htermT, htermR]
  have hmixEach : ∀ i, ((L i).law + (L2 i).law) t ≠ 0 →
      ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 →
      (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ •
          (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) =
        ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) •
          (((((L i).law + (L2 i).law) t)⁻¹ •
            (((L i).law + (L2 i).law).restrict t))) +
        (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) •
          (((((L i).law + (L2 i).law) r)⁻¹ •
            (((L i).law + (L2 i).law).restrict r)))) +
        (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) •
          (((((L i).law + (L2 i).law) q)⁻¹ •
            (((L i).law + (L2 i).law).restrict q)))) ∧
      ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ +
        ((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) +
        ((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ = 1) := by
    intro i hit hir hiq
    have hiA : ((L i).law + (L2 i).law) (t ∪ r) ≠ 0 :=
      fun h => hit (le_antisymm
        (h ▸ MeasureTheory.measure_mono Set.subset_union_left) bot_le)
    haveI := hfinSumI i
    obtain ⟨-, -, -, -, hpushEachAq, -, -, -⟩ := hpushAq id continuous_id
    obtain ⟨-, -, -, -, hpushEachTR, -, -, -⟩ := hpushTR id continuous_id
    obtain ⟨hmixAqI, hwSumAqI⟩ := hpushEachAq i hiA hiq
    obtain ⟨hmixTRI, -⟩ := hpushEachTR i hit hir
    simp only [hmapId] at hmixAqI hmixTRI
    refine ⟨?_, ?_⟩
    · have htermTi : ((((L i).law + (L2 i).law) (t ∪ r) *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) •
            ((((L i).law + (L2 i).law) t *
                (((L i).law + (L2 i).law) (t ∪ r))⁻¹) •
              (((((L i).law + (L2 i).law) t)⁻¹ •
                (((L i).law + (L2 i).law).restrict t))))) =
          (((L i).law + (L2 i).law) t *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) •
            (((((L i).law + (L2 i).law) t)⁻¹ •
              (((L i).law + (L2 i).law).restrict t))) := by
        rw [smul_smul, hcoeff (a := ((L i).law + (L2 i).law) t)
          (c := ((L i).law + (L2 i).law) (t ∪ r ∪ q)) hiA
          (MeasureTheory.measure_ne_top _ _)]
      have htermRi : ((((L i).law + (L2 i).law) (t ∪ r) *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) •
            ((((L i).law + (L2 i).law) r *
                (((L i).law + (L2 i).law) (t ∪ r))⁻¹) •
              (((((L i).law + (L2 i).law) r)⁻¹ •
                (((L i).law + (L2 i).law).restrict r))))) =
          (((L i).law + (L2 i).law) r *
              (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) •
            (((((L i).law + (L2 i).law) r)⁻¹ •
              (((L i).law + (L2 i).law).restrict r))) := by
        rw [smul_smul, hcoeff (a := ((L i).law + (L2 i).law) r)
          (c := ((L i).law + (L2 i).law) (t ∪ r ∪ q)) hiA
          (MeasureTheory.measure_ne_top _ _)]
      rw [hmixAqI, hmixTRI, smul_add, htermTi, htermRi]
    · have hmassAeqI : ((L i).law + (L2 i).law) (t ∪ r) =
          ((L i).law + (L2 i).law) t + ((L i).law + (L2 i).law) r :=
        MeasureTheory.measure_union hdtr hr.measurableSet
      have heq : ((L i).law + (L2 i).law) t *
            (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ +
          ((L i).law + (L2 i).law) r *
            (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ =
          ((L i).law + (L2 i).law) (t ∪ r) *
            (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ := by
        rw [hmassAeqI]
        ring
      rw [heq]
      exact hwSumAqI
  have hWLmix : OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) • ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) • ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹) • ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q))) ((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q))) := by
    rw [← hmixLim]
    refine ⟨hWLcondU.finite, ?_⟩
    intro u hu
    apply Filter.Tendsto.congr' _ (hWLcondU.apply hu)
    filter_upwards [hmassT.eventually (isOpen_compl_singleton.mem_nhds ht0),
      hmassR.eventually (isOpen_compl_singleton.mem_nhds hr0),
      hmassQ.eventually (isOpen_compl_singleton.mem_nhds hq0)] with i hit hir hiq
    exact congrArg (fun μ : MeasureTheory.Measure α => μ u)
      ((hmixEach i hit hir hiq).1)
  obtain ⟨-, -, -, -, -, -, -, hβall⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionPushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      s t r q hst hdtr hdtq hdrq hs ht hr hq hs0 hr0 hq0
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g)) ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g)) ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) ∧ (∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) f))) ∧ ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)).map g) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • ((((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)).map g)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) • ((((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)).map g) ∧ ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) = (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) s)⁻¹ • (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).restrict s).map g))) := by
    intro β _ _ _ g hg
    obtain ⟨h1, h2, h3, h4, -, -, h5, -⟩ := hβall g hg
    exact ⟨h1, h2, h3, h4, h5⟩
  exact ⟨hmassS, hwT, hwR, hwQ, hwSum, hratioU,
    hprod ht0 (MeasureTheory.measure_ne_top _ _),
    hWLs, hWLt, hWLcondU, hunivU, hmixLim, hmixEach,
    hchainLim, hcondUs, hβ⟩
