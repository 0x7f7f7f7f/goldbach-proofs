import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitOps
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → (M.law + M2.law) s ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))) (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) ∧ (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) Set.univ = 1 ∧ (∀ i, ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) Set.univ = 1)) ∧ (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) f) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) f))) ∧ (M.law s ≠ 0 → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((L i).law s)⁻¹ • ((L i).law.restrict s))) ((M.law s)⁻¹ • (M.law.restrict s)) ∧ Filter.Tendsto (fun i => (L i).law s * (((L i).law + (L2 i).law) s)⁻¹) (U : Filter ι) (nhds (M.law s * ((M.law + M2.law) s)⁻¹)) ∧ M.law s * ((M.law + M2.law) s)⁻¹ ≤ 1) ∧ (M2.law s ≠ 0 → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((L2 i).law s)⁻¹ • ((L2 i).law.restrict s))) ((M2.law s)⁻¹ • (M2.law.restrict s)) ∧ Filter.Tendsto (fun i => (L2 i).law s * (((L i).law + (L2 i).law) s)⁻¹) (U : Filter ι) (nhds (M2.law s * ((M.law + M2.law) s)⁻¹)) ∧ M2.law s * ((M.law + M2.law) s)⁻¹ ≤ 1) ∧ (∀ i, (L i).law s ≠ 0 → (L2 i).law s ≠ 0 → ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) = ((L i).law s * (((L i).law + (L2 i).law) s)⁻¹) • (((L i).law s)⁻¹ • ((L i).law.restrict s)) + ((L2 i).law s * (((L i).law + (L2 i).law) s)⁻¹) • (((L2 i).law s)⁻¹ • ((L2 i).law.restrict s)) ∧ (L i).law s * (((L i).law + (L2 i).law) s)⁻¹ + (L2 i).law s * (((L i).law + (L2 i).law) s)⁻¹ = 1) ∧ (M.law s ≠ 0 → M2.law s ≠ 0 → (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) = (M.law s * ((M.law + M2.law) s)⁻¹) • ((M.law s)⁻¹ • (M.law.restrict s)) + (M2.law s * ((M.law + M2.law) s)⁻¹) • ((M2.law s)⁻¹ • (M2.law.restrict s)) ∧ M.law s * ((M.law + M2.law) s)⁻¹ + M2.law s * ((M.law + M2.law) s)⁻¹ = 1) ∧ ∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s))).map g) ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) ∧ ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) Set.univ = 1 ∧ (∀ i, (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g) Set.univ ≤ 1 ∧ (((L i).law + (L2 i).law) s ≠ 0 → (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g) Set.univ = 1)) ∧ (∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g) f) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) f))) ∧ ∀ t : Set β, MeasurableSet t → (∀ i, (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g) t = ((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)) (g ⁻¹' t)) ∧ ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) t = (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) (g ⁻¹' t) ∧ (OAI.NumberTheory.BSD.RADCOM.ContinuitySet ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) t → Filter.Tendsto (fun i => (((((L i).law + (L2 i).law) s)⁻¹ • (((L i).law + (L2 i).law).restrict s)).map g) t) (U : Filter ι) (nhds (((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) t))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinL, hweak, -, -, -, hrestrict, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitOps data l m L M hf hOn hcomp hrr hrrM
  obtain ⟨hfinL2, hweak2, -, -, -, hrestrict2, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitOps data l m L2 M2 hf2 hOn2 hcomp2 hrr2 hrrM2
  obtain ⟨hfinSumI, hweakSum, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitMixture data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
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
  have hnorm : ∀ {μ : ι → MeasureTheory.Measure α}
      {μ0 : MeasureTheory.Measure α} {s : Set α},
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) μ μ0 →
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι)
        (fun i => (μ i).restrict s) (μ0.restrict s) →
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ0 s → μ0 s ≠ 0 →
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι)
        (fun i => ((μ i) s)⁻¹ • ((μ i).restrict s))
        ((μ0 s)⁻¹ • (μ0.restrict s)) := by
    intro μ μ0 s hμ hres hs hne0
    haveI := hμ.finite
    have hfin0 : μ0 s ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have hinv : Filter.Tendsto (fun i => ((μ i) s)⁻¹) (U : Filter ι)
        (nhds ((μ0 s)⁻¹)) := Filter.Tendsto.inv (hμ.apply hs)
    refine ⟨⟨?_⟩, ?_⟩
    · rw [MeasureTheory.Measure.smul_apply,
        MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne0))
        (MeasureTheory.measure_lt_top _ _)
    · intro t ht
      have ht' : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (μ0.restrict s) t := by
        refine ⟨ht.measurableSet, ?_⟩
        have h0 := ht.null
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left (ENNReal.inv_ne_zero.mpr hfin0)
      have htend := ENNReal.Tendsto.mul hinv
        (Or.inl (ENNReal.inv_ne_zero.mpr hfin0))
        (hres.apply ht') (Or.inr (ENNReal.inv_ne_top.mpr hne0))
      simpa only [MeasureTheory.Measure.smul_apply, smul_eq_mul] using htend
  have hpushWL : ∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β]
      [BorelSpace β] {μ : ι → MeasureTheory.Measure α}
      {μ0 : MeasureTheory.Measure α} (g : α → β), Continuous g →
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) μ μ0 →
      OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι)
        (fun i => (μ i).map g) (μ0.map g) := by
    intro β _ _ _ μ μ0 g hg hμ
    haveI := hμ.finite
    refine ⟨⟨?_⟩, ?_⟩
    · rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ]
      simp only [Set.preimage_univ]
      exact MeasureTheory.measure_lt_top _ _
    · intro t ht
      have hpre : OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ0 (g ⁻¹' t) := by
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
      have hconv := hμ.apply hpre
      simp only [MeasureTheory.Measure.map_apply hg.measurable ht.measurableSet]
      exact hconv
  have hterm : ∀ {a c x : ENNReal}, a ≠ 0 → a ≠ ⊤ →
      (a * c⁻¹) * (a⁻¹ * x) = c⁻¹ * x := by
    intro a c x ha haTop
    have heq : (a * c⁻¹) * (a⁻¹ * x) = (a * a⁻¹) * (c⁻¹ * x) := by ring
    rw [heq, ENNReal.mul_inv_cancel ha haTop, one_mul]
  have hdecomp : ∀ {μ ν : MeasureTheory.Measure α} {s : Set α},
      MeasureTheory.IsFiniteMeasure μ → MeasureTheory.IsFiniteMeasure ν →
      μ s ≠ 0 → ν s ≠ 0 →
      ((μ + ν) s)⁻¹ • ((μ + ν).restrict s) =
        (μ s * ((μ + ν) s)⁻¹) • ((μ s)⁻¹ • (μ.restrict s)) +
          (ν s * ((μ + ν) s)⁻¹) • ((ν s)⁻¹ • (ν.restrict s)) ∧
        μ s * ((μ + ν) s)⁻¹ + ν s * ((μ + ν) s)⁻¹ = 1 := by
    intro μ ν s hμfin hνfin hμ0 hν0
    haveI := hμfin
    haveI := hνfin
    have hsumNe : (μ + ν) s ≠ 0 := by
      simp only [MeasureTheory.Measure.coe_add, Pi.add_apply]
      exact fun h => hμ0 ((add_eq_zero.mp h).1)
    have hsumFin : (μ + ν) s ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    constructor
    · ext t ht
      simp only [MeasureTheory.Measure.coe_add, Pi.add_apply,
        MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply ht,
        smul_eq_mul]
      rw [hterm hμ0 (MeasureTheory.measure_ne_top _ _),
        hterm hν0 (MeasureTheory.measure_ne_top _ _), ← mul_add]
    · have heq : μ s * ((μ + ν) s)⁻¹ + ν s * ((μ + ν) s)⁻¹ =
          (μ s + ν s) * ((μ + ν) s)⁻¹ := (right_distrib _ _ _).symm
      rw [heq]
      simp only [MeasureTheory.Measure.coe_add, Pi.add_apply]
      exact ENNReal.mul_inv_cancel hsumNe hsumFin
  have hweightLe : ∀ {μ ν : MeasureTheory.Measure α} {s : Set α},
      MeasureTheory.IsFiniteMeasure μ → MeasureTheory.IsFiniteMeasure ν →
      (μ + ν) s ≠ 0 → μ s * ((μ + ν) s)⁻¹ ≤ 1 ∧ μ s * ((ν + μ) s)⁻¹ ≤ 1 := by
    intro μ ν s hμfin hνfin hsumNe
    haveI := hμfin
    haveI := hνfin
    have hle : μ s ≤ (μ + ν) s := by
      simp only [MeasureTheory.Measure.coe_add, Pi.add_apply]
      exact le_self_add
    have hle2 : μ s ≤ (ν + μ) s := by
      simp only [MeasureTheory.Measure.coe_add, Pi.add_apply]
      exact le_add_of_nonneg_left bot_le
    have hsumNe2 : (ν + μ) s ≠ 0 := by
      simp only [MeasureTheory.Measure.coe_add, Pi.add_apply] at hsumNe ⊢
      intro h
      exact hsumNe (by
        have h1 : ν s = 0 := le_antisymm (h ▸ le_self_add) bot_le
        have h2 : μ s = 0 :=
          le_antisymm (h ▸ le_add_of_nonneg_left bot_le) bot_le
        simp [h2, h1])
    constructor
    · calc μ s * ((μ + ν) s)⁻¹ ≤ (μ + ν) s * ((μ + ν) s)⁻¹ := by
            first | gcongr | exact ENNReal.mul_mono hle le_rfl
        _ = 1 := ENNReal.mul_inv_cancel hsumNe (MeasureTheory.measure_ne_top _ _)
    · calc μ s * ((ν + μ) s)⁻¹ ≤ (ν + μ) s * ((ν + μ) s)⁻¹ := by
            first | gcongr | exact ENNReal.mul_mono hle2 le_rfl
        _ = 1 := ENNReal.mul_inv_cancel hsumNe2 (MeasureTheory.measure_ne_top _ _)
  intro s hs hne
  obtain ⟨hs1, hs2⟩ := hsplit hs
  obtain ⟨hmass, hcond, hunivLim, hunivEach, hint⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s hs hne
  have hmass' : Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s)
      (U : Filter ι) (nhds ((M.law + M2.law) s)) := hweakSum.apply hs
  have hfinSum : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := by
    haveI := hfinM
    haveI := hfinM2
    infer_instance
  have hinvSum : Filter.Tendsto (fun i => (((L i).law + (L2 i).law) s)⁻¹)
      (U : Filter ι) (nhds (((M.law + M2.law) s)⁻¹)) :=
    Filter.Tendsto.inv hmass'
  refine ⟨hmass, hcond, hunivLim, hunivEach, hint, ?_, ?_, ?_, ?_, ?_⟩
  · intro hM0
    refine ⟨hnorm hweak (hrestrict s hs1) hs1 hM0, ?_,
      (hweightLe hfinM hfinM2 hne).1⟩
    exact ENNReal.Tendsto.mul (hweak.apply hs1) (Or.inl hM0) hinvSum
      (Or.inl (ENNReal.inv_ne_zero.mpr (MeasureTheory.measure_ne_top _ _)))
  · intro hM20
    refine ⟨hnorm hweak2 (hrestrict2 s hs2) hs2 hM20, ?_,
      (hweightLe hfinM2 hfinM (by
        simp only [MeasureTheory.Measure.coe_add, Pi.add_apply] at hne ⊢
        intro h
        exact hne (by
          have h1 : M.law s = 0 :=
            le_antisymm (h ▸ le_add_of_nonneg_left bot_le) bot_le
          have h2 : M2.law s = 0 := le_antisymm (h ▸ le_self_add) bot_le
          simp [h1, h2]))).2⟩
    exact ENNReal.Tendsto.mul (hweak2.apply hs2) (Or.inl hM20) hinvSum
      (Or.inl (ENNReal.inv_ne_zero.mpr (MeasureTheory.measure_ne_top _ _)))
  · intro i hi hi2
    exact hdecomp (hfinL i) (hfinL2 i) hi hi2
  · intro hM0 hM20
    exact hdecomp hfinM hfinM2 hM0 hM20
  · intro β _ _ _ g hg
    have hmapWL := hpushWL g hg hcond
    refine ⟨hmapWL, ?_, ?_, ?_, ?_⟩
    · rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ]
      simp only [Set.preimage_univ]
      exact hunivLim
    · intro i
      constructor
      · rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ]
        simp only [Set.preimage_univ]
        exact (hunivEach i).1
      · intro hi
        rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ]
        simp only [Set.preimage_univ]
        exact (hunivEach i).2 hi
    · intro f hfcont hbound
      obtain ⟨C, hC⟩ := hbound
      have heq : ∀ i, MeasureTheory.integral
          (((((L i).law + (L2 i).law) s)⁻¹ •
            (((L i).law + (L2 i).law).restrict s)).map g) f =
          MeasureTheory.integral
            ((((L i).law + (L2 i).law) s)⁻¹ •
              (((L i).law + (L2 i).law).restrict s)) (f ∘ g) := by
        intro i
        exact MeasureTheory.integral_map hg.measurable.aemeasurable
          hfcont.measurable.aestronglyMeasurable
      have heqM : MeasureTheory.integral
          ((((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)).map g) f =
          MeasureTheory.integral
            (((M.law + M2.law) s)⁻¹ • ((M.law + M2.law).restrict s)) (f ∘ g) :=
        MeasureTheory.integral_map hg.measurable.aemeasurable
          hfcont.measurable.aestronglyMeasurable
      rw [funext heq, heqM]
      exact hint (f ∘ g) (hfcont.comp hg) ⟨C, fun x => hC (g x)⟩
    · intro t ht
      refine ⟨fun i => MeasureTheory.Measure.map_apply hg.measurable ht,
        MeasureTheory.Measure.map_apply hg.measurable ht, ?_⟩
      intro htcont
      exact hmapWL.apply htcont
