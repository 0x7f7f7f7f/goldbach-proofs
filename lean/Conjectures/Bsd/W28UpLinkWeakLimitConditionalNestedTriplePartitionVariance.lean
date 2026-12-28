import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

set_option maxHeartbeats 400000 in
theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionVariance : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ s t r q : Set α, s ⊆ t → Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) s ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → Filter.Tendsto (fun i => ((L i).law + (L2 i).law) s) (U : Filter ι) (nhds ((M.law + M2.law) s)) ∧ ((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ + (M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹) + (M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ = 1 ∧ (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → (∀ a b c d : ℝ, a = MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) f → b = MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) f → c = MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)) f → d = MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)) f → MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) (fun y => (f y - a) ^ 2) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)) (fun y => (f y - b) ^ 2) + (b - a) ^ 2) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)) (fun y => (f y - c) ^ 2) + (c - a) ^ 2)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)) (fun y => (f y - d) ^ 2) + (d - a) ^ 2) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ∀ a b c d : ℝ, a = MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) f → b = MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) f → c = MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)) f → d = MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) f → MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) (fun y => (f y - a) ^ 2) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • (((L i).law + (L2 i).law).restrict t)) (fun y => (f y - b) ^ 2) + (b - a) ^ 2) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • (((L i).law + (L2 i).law).restrict r)) (fun y => (f y - c) ^ 2) + (c - a) ^ 2)) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • (((L i).law + (L2 i).law).restrict q)) (fun y => (f y - d) ^ 2) + (d - a) ^ 2)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))) (fun y => (f y - a) ^ 2)) (U : Filter ι) (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))) (fun y => (f y - a) ^ 2))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x : β, |f x| ≤ C) → (∀ a b c d : ℝ, a = MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) f → b = MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)).map g) f → c = MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)).map g) f → d = MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)).map g) f → MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) (fun y => (f y - a) ^ 2) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • ((M.law + M2.law).restrict t)).map g) (fun y => (f y - b) ^ 2) + (b - a) ^ 2) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • ((M.law + M2.law).restrict r)).map g) (fun y => (f y - c) ^ 2) + (c - a) ^ 2)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • ((M.law + M2.law).restrict q)).map g) (fun y => (f y - d) ^ 2) + (d - a) ^ 2) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • (((L i).law + (L2 i).law).restrict (t ∪ r ∪ q))).map g) (fun y => (f y - a) ^ 2)) (U : Filter ι) (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • ((M.law + M2.law).restrict (t ∪ r ∪ q))).map g) (fun y => (f y - a) ^ 2)))))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinSumI, hweakSum, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitMixture data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  have hfinLim : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := hweakSum.finite
  intro s t r q hst hdtr hdtq hdrq hs ht hr hq hs0 hr0 hq0
  have ht0 : (M.law + M2.law) t ≠ 0 :=
    fun h => hs0 (le_antisymm (h ▸ MeasureTheory.measure_mono hst) bot_le)
  obtain ⟨hmas, hwt, hα, hβ⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 s t r q hst hdtr hdtq hdrq hs ht hr hq hs0 hr0 hq0
  have hp {μ : MeasureTheory.Measure α} (hμ : MeasureTheory.IsFiniteMeasure μ) {u : Set α}
      (hu : μ u ≠ 0) : MeasureTheory.IsProbabilityMeasure ((μ u)⁻¹ • μ.restrict u) := by
    constructor
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, smul_eq_mul, ENNReal.inv_mul_cancel hu (MeasureTheory.measure_ne_top _ _)]
  have hsquare {γ : Type} {f : γ → ℝ} (h : ∃ B : ℝ, ∀ x, |f x| ≤ B) (a : ℝ) :
      ∃ B : ℝ, ∀ x, |(f x - a)^2| ≤ B := by
    obtain ⟨B,hB⟩ := h
    refine ⟨(B+|a|)^2, fun x => ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hB x) le_rfl)) _
  have hshift {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ]
      {μ : MeasureTheory.Measure γ} (hμ : MeasureTheory.IsProbabilityMeasure μ)
      {f : γ → ℝ} (hc : Continuous f) (h : ∃ B : ℝ, ∀ x, |f x| ≤ B) (a : ℝ)
      {b : ℝ} (hb : b = MeasureTheory.integral μ f) :
      MeasureTheory.integral μ (fun y => (f y - a)^2) =
        MeasureTheory.integral μ (fun y => (f y - b)^2) + (b-a)^2 := by
    subst b
    obtain ⟨B,hB⟩ := h
    have hl : MeasureTheory.MemLp f 2 μ := MeasureTheory.MemLp.of_bound hc.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)
    have hk : MeasureTheory.MemLp (fun y => f y - a) 2 μ := hl.sub (MeasureTheory.memLp_const a)
    have hv := (ProbabilityTheory.variance_eq_sub hk).symm
    rw [ProbabilityTheory.variance_sub_const hl.aestronglyMeasurable,
      ProbabilityTheory.variance_eq_integral hl.aemeasurable,
      MeasureTheory.integral_sub (hl.integrable one_le_two) (MeasureTheory.integrable_const a)] at hv
    simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hv
    have hx : ((fun y => f y - a) ^ 2) = (fun y => (f y - a) ^ 2) := by
      funext y
      simp only [Pi.pow_apply]
    rw [hx] at hv
    exact sub_eq_iff_eq_add.mp hv
  refine ⟨hmas, hwt, ?_, ?_⟩
  · intro f hc hB a b c d ha hb hc' hd
    obtain ⟨he, heach, htend, -⟩ := hα (fun y => (f y - a)^2)
      ((hc.sub continuous_const).pow 2) (hsquare hB a)
    refine ⟨?_, ?_, htend⟩
    · rw [he, hshift (hp hfinLim ht0) hc hB a hb, hshift (hp hfinLim hr0) hc hB a hc',
        hshift (hp hfinLim hq0) hc hB a hd]
    · intro i hit hir hiq a' b' c' d' ha' hb' hc'' hd'
      have hi := (hα (fun y => (f y - a')^2) ((hc.sub continuous_const).pow 2)
        (hsquare hB a')).2.1 i hit hir hiq
      rw [hi, hshift (hp (hfinSumI i) hit) hc hB a' hb', hshift (hp (hfinSumI i) hir) hc hB a' hc'',
        hshift (hp (hfinSumI i) hiq) hc hB a' hd']
  · intro β _ _ _ g hg f hc hB a b c d ha hb hc' hd
    obtain ⟨he, -, htend, -⟩ := hβ g hg (fun y => (f y - a)^2)
      ((hc.sub continuous_const).pow 2) (hsquare hB a)
    have hmap {μ : MeasureTheory.Measure α} (h : MeasureTheory.IsProbabilityMeasure μ) :
        MeasureTheory.IsProbabilityMeasure (μ.map g) :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr h
    refine ⟨?_, htend⟩
    rw [he, hshift (hmap (hp hfinLim ht0)) hc hB a hb, hshift (hmap (hp hfinLim hr0)) hc hB a hc',
      hshift (hmap (hp hfinLim hq0)) hc hB a hd]
