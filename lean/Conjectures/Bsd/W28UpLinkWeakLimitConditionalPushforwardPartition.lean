import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitOps
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalPushforwardPartition : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s t : Set α, Disjoint s t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → (M.law + M2.law) s ≠ 0 → (M.law + M2.law) t ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) t) (U : Filter ι) (nhds ((M.law + M2.law) t)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) (s ∪ t)) (U : Filter ι) (nhds ((M.law + M2.law) (s ∪ t))) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))) (((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t))) ∧ (((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t))) Set.univ = 1 ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹)) ∧ Filter.Tendsto (fun i => ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) (U : Filter ι) (nhds ((M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹)) ∧ (M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹ ≤ 1 ∧ (M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹ ≤ 1 ∧ (M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹ + (M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹ = 1 ∧ (((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t))) = ((M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹) • (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) + ((M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹) • (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) ∧ ∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g)) (((((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t)))).map g) ∧ (((((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t)))).map g) Set.univ = 1 ∧ (∀ i, ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) (s ∪ t) ≠ 0 → ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g) Set.univ = 1)) ∧ (∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral (((((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t)))).map g) f))) ∧ (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((L i).law + (L2 i).law) t ≠ 0 → ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g) = (((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) • ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) + (((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) • ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g) ∧ ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ + ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ = 1) ∧ (((((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t)))).map g) = ((M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹) • (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) + ((M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹) • (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) • ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) + (((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) • ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g)) (((M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹) • (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) + ((M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹) • (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g)) ∧ ∀ u : Set β, MeasurableSet u → (∀ i, ((L i).law + (L2 i).law) s ≠ 0 → ((L i).law + (L2 i).law) t ≠ 0 → ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g) u = ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ * ((((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) u + ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ * ((((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t))).map g) u) ∧ (((((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t)))).map g) u = (M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹ * (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s))).map g) u + (M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹ * (((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t))).map g) u ∧ (OAI.NumberTheory.BSD.RADCOM.ContinuitySet (((((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t)))).map g) u → Filter.Tendsto (fun i => ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ • (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g) u) (U : Filter ι) (nhds ((((((M.law + M2.law) (s ∪ t))⁻¹ • ((M.law + M2.law).restrict (s ∪ t)))).map g) u))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinSumI, hweakSum, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitMixture data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  have hfinLim : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := hweakSum.finite
  have hterm : ∀ {a c x : ENNReal}, a ≠ 0 → a ≠ ⊤ →
      (a * c⁻¹) * (a⁻¹ * x) = c⁻¹ * x := by
    intro a c x ha haTop
    have heq : (a * c⁻¹) * (a⁻¹ * x) = (a * a⁻¹) * (c⁻¹ * x) := by ring
    rw [heq, ENNReal.mul_inv_cancel ha haTop, one_mul]
  have hdecomp : ∀ {μ : MeasureTheory.Measure α} {s t : Set α},
      Disjoint s t → MeasurableSet s → MeasurableSet t →
      MeasureTheory.IsFiniteMeasure μ → μ s ≠ 0 → μ t ≠ 0 →
      ((μ (s ∪ t))⁻¹ • (μ.restrict (s ∪ t))) =
        (μ s * (μ (s ∪ t))⁻¹) • ((μ s)⁻¹ • (μ.restrict s)) +
          (μ t * (μ (s ∪ t))⁻¹) • ((μ t)⁻¹ • (μ.restrict t)) ∧
        μ s * (μ (s ∪ t))⁻¹ + μ t * (μ (s ∪ t))⁻¹ = 1 := by
    intro μ s t hdisj hs ht hfin hs0 ht0
    haveI := hfin
    have hunion : μ (s ∪ t) = μ s + μ t := MeasureTheory.measure_union hdisj ht
    have hUne : μ (s ∪ t) ≠ 0 := by
      rw [hunion]
      exact fun h => hs0 (le_antisymm (h ▸ le_self_add) bot_le)
    constructor
    · ext u hu
      have hset : u ∩ (s ∪ t) = (u ∩ s) ∪ (u ∩ t) :=
        Set.inter_union_distrib_left u s t
      have hdisj2 : Disjoint (u ∩ s) (u ∩ t) :=
        hdisj.mono Set.inter_subset_right Set.inter_subset_right
      simp only [MeasureTheory.Measure.coe_add, Pi.add_apply,
        MeasureTheory.Measure.smul_apply,
        MeasureTheory.Measure.restrict_apply hu, smul_eq_mul]
      rw [hset, MeasureTheory.measure_union hdisj2 (hu.inter ht),
        hterm hs0 (MeasureTheory.measure_ne_top _ _),
        hterm ht0 (MeasureTheory.measure_ne_top _ _), ← mul_add]
    · have heq : μ s * (μ (s ∪ t))⁻¹ + μ t * (μ (s ∪ t))⁻¹ =
          (μ s + μ t) * (μ (s ∪ t))⁻¹ := (right_distrib _ _ _).symm
      rw [heq, ← hunion]
      exact ENNReal.mul_inv_cancel hUne (MeasureTheory.measure_ne_top _ _)
  have hweightLe : ∀ {μ : MeasureTheory.Measure α} {s u : Set α},
      s ⊆ u → MeasureTheory.IsFiniteMeasure μ → μ u ≠ 0 →
      μ s * (μ u)⁻¹ ≤ 1 := by
    intro μ s u hsub hfin hu0
    haveI := hfin
    calc μ s * (μ u)⁻¹ ≤ μ u * (μ u)⁻¹ := by
          first | gcongr | exact ENNReal.mul_mono (MeasureTheory.measure_mono hsub) le_rfl
      _ = 1 := ENNReal.mul_inv_cancel hu0 (MeasureTheory.measure_ne_top _ _)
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
  intro s t hdisj hs ht hs0 ht0
  have hU : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (s ∪ t) :=
    hCSunion hs ht
  have hUne : (M.law + M2.law) (s ∪ t) ≠ 0 :=
    fun h => hs0 (le_antisymm (h ▸ MeasureTheory.measure_mono Set.subset_union_left) bot_le)
  obtain ⟨hmassS, hcondS, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s hs hs0
  obtain ⟨hmassT, hcondT, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t ht ht0
  obtain ⟨hmassU, hcondU, hunivU, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 (s ∪ t) hU hUne
  obtain ⟨-, -, -, -, -, -, -, -, -, hpushU⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 (s ∪ t) hU hUne
  haveI := hfinLim
  have hweightS : Filter.Tendsto
      (fun i => ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹)
      (U : Filter ι) (nhds ((M.law + M2.law) s * ((M.law + M2.law) (s ∪ t))⁻¹)) :=
    ENNReal.Tendsto.mul hmassS (Or.inl hs0) (Filter.Tendsto.inv hmassU)
      (Or.inl (ENNReal.inv_ne_zero.mpr (MeasureTheory.measure_ne_top _ _)))
  have hweightT : Filter.Tendsto
      (fun i => ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹)
      (U : Filter ι) (nhds ((M.law + M2.law) t * ((M.law + M2.law) (s ∪ t))⁻¹)) :=
    ENNReal.Tendsto.mul hmassT (Or.inl ht0) (Filter.Tendsto.inv hmassU)
      (Or.inl (ENNReal.inv_ne_zero.mpr (MeasureTheory.measure_ne_top _ _)))
  have hdecompLim := hdecomp hdisj hs.measurableSet ht.measurableSet hfinLim hs0 ht0
  have hdecompEach : ∀ i, ((L i).law + (L2 i).law) s ≠ 0 →
      ((L i).law + (L2 i).law) t ≠ 0 →
      ((((L i).law + (L2 i).law) (s ∪ t))⁻¹ •
          (((L i).law + (L2 i).law).restrict (s ∪ t))) =
        (((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) •
          ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) +
        (((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) •
          ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) ∧
      ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ +
        ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ = 1 := by
    intro i hiS hiT
    exact hdecomp hdisj hs.measurableSet ht.measurableSet (hfinSumI i) hiS hiT
  refine ⟨hmassS, hmassT, hmassU, hcondU, hunivU, hweightS, hweightT,
    hweightLe Set.subset_union_left hfinLim hUne,
    hweightLe Set.subset_union_right hfinLim hUne, hdecompLim.2,
    hdecompLim.1, ?_⟩
  intro β _ _ _ g hg
  obtain ⟨hmapWL, hunivP, hunivEachP, hintP, -⟩ := hpushU g hg
  have hpushDecomp : ∀ {μ ν ρ : MeasureTheory.Measure α} {a b : ENNReal},
      μ = a • ν + b • ρ →
      μ.map g = a • (ν.map g) + b • (ρ.map g) := by
    intro μ ν ρ a b hμ
    ext u hu
    have happ := congrArg (fun θ : MeasureTheory.Measure α => θ (g ⁻¹' u)) hμ
    simp only [MeasureTheory.Measure.coe_add, Pi.add_apply,
      MeasureTheory.Measure.smul_apply, smul_eq_mul] at happ
    rw [MeasureTheory.Measure.map_apply hg.measurable hu, happ]
    simp only [MeasureTheory.Measure.coe_add, Pi.add_apply,
      MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.map_apply hg.measurable hu]
  have hpushEach : ∀ i, ((L i).law + (L2 i).law) s ≠ 0 →
      ((L i).law + (L2 i).law) t ≠ 0 →
      ((((((L i).law + (L2 i).law) (s ∪ t))⁻¹ •
          (((L i).law + (L2 i).law).restrict (s ∪ t)))).map g) =
        (((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) •
          ((((((L i).law + (L2 i).law) s)⁻¹ •
            (((L i).law + (L2 i).law).restrict s))).map g) +
        (((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹) •
          ((((((L i).law + (L2 i).law) t)⁻¹ •
            (((L i).law + (L2 i).law).restrict t))).map g) ∧
      ((L i).law + (L2 i).law) s * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ +
        ((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (s ∪ t))⁻¹ = 1 := by
    intro i hiS hiT
    exact ⟨hpushDecomp (hdecompEach i hiS hiT).1, (hdecompEach i hiS hiT).2⟩
  have hpushLim := hpushDecomp hdecompLim.1
  refine ⟨hmapWL, hunivP, hunivEachP, hintP, hpushEach, hpushLim, ?_, ?_⟩
  · rw [← hpushLim]
    refine ⟨hmapWL.finite, ?_⟩
    intro u hu
    apply Filter.Tendsto.congr' _ (hmapWL.apply hu)
    filter_upwards [hmassS.eventually (isOpen_compl_singleton.mem_nhds hs0),
      hmassT.eventually (isOpen_compl_singleton.mem_nhds ht0)] with i hiS hiT
    exact congrArg (fun μ : MeasureTheory.Measure β => μ u)
      ((hpushEach i hiS hiT).1)
  · intro u hu
    refine ⟨?_, ?_, fun hucont => hmapWL.apply hucont⟩
    · intro i hiS hiT
      have happ := congrArg (fun μ : MeasureTheory.Measure β => μ u)
        ((hpushEach i hiS hiT).1)
      simpa only [MeasureTheory.Measure.coe_add, Pi.add_apply,
        MeasureTheory.Measure.smul_apply, smul_eq_mul] using happ
    · have happ := congrArg (fun μ : MeasureTheory.Measure β => μ u) hpushLim
      simpa only [MeasureTheory.Measure.coe_add, Pi.add_apply,
        MeasureTheory.Measure.smul_apply, smul_eq_mul] using happ
