import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionExpMoment
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionExpMomentJensen : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ θ a : ℝ, Real.exp (θ * (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f - a)) ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) f - a)) ≤ MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) f - a)) ≤ MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) f - a)) ≤ MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => Real.exp (θ * (f y - a))) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → Real.exp (θ * (MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) f - a)) ≤ MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) f - a)) ≤ MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) f - a)) ≤ MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) f - a)) ≤ MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) (fun y => Real.exp (θ * (f y - a)))) ∧ Filter.Tendsto (fun i => Real.exp (θ * (MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) f - a))) U (nhds (Real.exp (θ * (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f - a)))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => Real.exp (θ * (f y - a))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => Real.exp (θ * (f y - a)))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ θ a : ℝ, Real.exp (θ * (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f - a)) ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) f - a)) ≤ MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) f - a)) ≤ MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => Real.exp (θ * (f y - a))) ∧ Real.exp (θ * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) f - a)) ≤ MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => Real.exp (θ * (f y - a))) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → Real.exp (θ * (MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) f - a)) ≤ MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.exp (θ * (f y - a)))) ∧ Filter.Tendsto (fun i => Real.exp (θ * (MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) f - a))) U (nhds (Real.exp (θ * (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f - a)))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => Real.exp (θ * (f y - a))) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => Real.exp (θ * (f y - a))))))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinSumI, hweakSum, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitMixture data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  have hfinLim : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := hweakSum.finite
  intro t r q hdtr hdtq hdrq ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hα, hβ⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t t r q le_rfl hdtr hdtq hdrq ht ht hr hq ht0 hr0 hq0
  have hu {μ : MeasureTheory.Measure α} (hμ : μ t ≠ 0) : μ (t ∪ r ∪ q) ≠ 0 :=
    fun hz => hμ (le_antisymm ((MeasureTheory.measure_mono
      (show t ⊆ t ∪ r ∪ q from fun _ h => Or.inl (Or.inl h))).trans hz.le) bot_le)
  have hp {μ : MeasureTheory.Measure α} (hμ : MeasureTheory.IsFiniteMeasure μ) {u : Set α}
      (hu : μ u ≠ 0) : MeasureTheory.IsProbabilityMeasure ((μ u)⁻¹ • μ.restrict u) := by
    constructor
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, smul_eq_mul, ENNReal.inv_mul_cancel hu (MeasureTheory.measure_ne_top _ _)]
  have bd {γ : Type} {f : γ → ℝ} (hf : ∃ B, ∀ x, |f x| ≤ B) (θ a : ℝ) :
      ∃ B, ∀ x, |Real.exp (θ * (f x - a))| ≤ B := by
    obtain ⟨B,hB⟩ := hf
    refine ⟨Real.exp (|θ| * (B + |a|)), fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hB x) le_rfl)) (abs_nonneg _)
  have jj {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ]
      {f : γ → ℝ} (hc : Continuous f) (hb : ∃ C, ∀ x, |f x| ≤ C) (θ a : ℝ)
      {μ : MeasureTheory.Measure γ} (hp : MeasureTheory.IsProbabilityMeasure μ) :
      Real.exp (θ * (MeasureTheory.integral μ f - a)) ≤
        MeasureTheory.integral μ (fun y => Real.exp (θ * (f y - a))) := by
    obtain ⟨C,hC⟩ := bd hb θ a
    obtain ⟨B,hB⟩ := hb
    have hi := (MeasureTheory.MemLp.of_bound (μ := μ) (p := 1) hc.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)).integrable le_rfl
    have ce : Continuous (fun x => Real.exp (θ * (f x - a))) := by fun_prop
    have he := (MeasureTheory.MemLp.of_bound (μ := μ) (p := 1) ce.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)).integrable le_rfl
    have hs : MeasureTheory.Integrable (fun x => f x - a) μ := hi.sub (MeasureTheory.integrable_const a)
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hs.const_mul θ) he
    simpa only [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hi (MeasureTheory.integrable_const a),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] using h
  constructor
  · intro f hc hb θ a
    obtain ⟨_,_,htd,_⟩ := hα f hc hb
    refine ⟨jj hc hb θ a (hp hfinLim (hu ht0)), jj hc hb θ a (hp hfinLim ht0),
      jj hc hb θ a (hp hfinLim hr0), jj hc hb θ a (hp hfinLim hq0), ?_,
      ((htd.sub_const a).const_mul θ).rexp,
      (hα _ (Real.continuous_exp.comp (continuous_const.mul (hc.sub continuous_const))) (bd hb θ a)).2.2.1⟩
    intro i it ir iq
    exact ⟨jj hc hb θ a (hp (hfinSumI i) (hu it)), jj hc hb θ a (hp (hfinSumI i) it),
      jj hc hb θ a (hp (hfinSumI i) ir), jj hc hb θ a (hp (hfinSumI i) iq)⟩
  · intro β _ _ _ g hg f hc hb θ a
    have hmap {μ : MeasureTheory.Measure α} (h : MeasureTheory.IsProbabilityMeasure μ) :
        MeasureTheory.IsProbabilityMeasure (μ.map g) :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr h
    obtain ⟨_,_,htd,_⟩ := hβ g hg f hc hb
    exact ⟨jj hc hb θ a (hmap (hp hfinLim (hu ht0))), jj hc hb θ a (hmap (hp hfinLim ht0)),
      jj hc hb θ a (hmap (hp hfinLim hr0)), jj hc hb θ a (hmap (hp hfinLim hq0)),
      fun i it _ _ => jj hc hb θ a (hmap (hp (hfinSumI i) (hu it))),
      ((htd.sub_const a).const_mul θ).rexp,
      (hβ g hg _ (Real.continuous_exp.comp (continuous_const.mul (hc.sub continuous_const))) (bd hb θ a)).2.2.1⟩
