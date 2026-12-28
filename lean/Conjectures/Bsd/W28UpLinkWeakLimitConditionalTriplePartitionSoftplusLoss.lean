import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionSoftplusLoss : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ)))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ)))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ)))) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => max (f y - a) 0) ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => max (f y - a) 0) + δ * Real.log 2 ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ)))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ)))) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => max (f y - a) 0) ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))) ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => max (f y - a) 0) + δ * Real.log 2 ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ * Real.log (1 + Real.exp ((f y - a) / δ))))))))) := by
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
  let P := fun (δ a x : ℝ) => δ * Real.log (1 + Real.exp ((x - a) / δ))
  have cp (δ a : ℝ) (hd : 0 < δ) : Continuous (P δ a) := by
    unfold P
    apply Continuous.mul continuous_const
    apply Continuous.log
    · fun_prop
    · intro x
      positivity
  have pt (δ a x : ℝ) (hd : 0 < δ) :
      max (x-a) 0 ≤ P δ a x ∧ P δ a x ≤ max (x-a) 0 + δ * Real.log 2 := by
    unfold P
    constructor
    · apply max_le
      · rw [mul_comm, ← div_le_iff₀ hd]
        exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
      · exact mul_nonneg hd.le (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))
    · have h0 := Real.one_le_exp_iff.mpr (div_nonneg (le_max_right (x-a) 0) hd.le)
      have h1 := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left (x-a) 0) hd.le)
      have h2 := Real.log_le_log (by positivity : 0 < 1 + Real.exp ((x-a)/δ))
        (show 1 + Real.exp ((x-a)/δ) ≤ Real.exp (max (x-a) 0 / δ) * 2 by linarith)
      rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hd.le
      rwa [mul_add, mul_comm δ (_ / δ), div_mul_cancel₀ _ hd.ne'] at h3
  have bd {γ : Type} {f : γ → ℝ} (h : ∃ B : ℝ, ∀ x, |f x| ≤ B) (δ a : ℝ) (hd : 0 < δ) :
      ∃ B : ℝ, ∀ x, |P δ a (f x)| ≤ B := by
    obtain ⟨B,hB⟩ := h
    refine ⟨B+|a|+δ*Real.log 2, fun x => ?_⟩
    obtain ⟨hl,hu'⟩ := pt δ a (f x) hd
    rw [abs_of_nonneg ((le_max_right _ _).trans hl)]
    apply hu'.trans
    refine add_le_add ?_ le_rfl
    have hh := (abs_sub (f x) a).trans (add_le_add (hB x) (le_refl |a|))
    exact max_le ((le_abs_self _).trans hh) ((abs_nonneg _).trans hh)
  have jj {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ]
      {f : γ → ℝ} (hc : Continuous f) (hb : ∃ C, ∀ x, |f x| ≤ C) (δ a : ℝ) (hd : 0 < δ)
      {μ : MeasureTheory.Measure γ} (hμ : MeasureTheory.IsProbabilityMeasure μ) :
      MeasureTheory.integral μ (fun y => max (f y - a) 0) ≤ MeasureTheory.integral μ (fun y => P δ a (f y)) ∧
      MeasureTheory.integral μ (fun y => P δ a (f y)) ≤ MeasureTheory.integral μ (fun y => max (f y - a) 0) + δ * Real.log 2 ∧
      0 ≤ MeasureTheory.integral μ (fun y => P δ a (f y)) := by
    obtain ⟨C,hC⟩ := bd hb δ a hd
    have hi : MeasureTheory.Integrable (fun y => P δ a (f y)) μ :=
      (MeasureTheory.MemLp.of_bound (μ := μ) (p := 1) ((cp δ a hd).comp hc).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC x)).integrable le_rfl
    have hm : MeasureTheory.Integrable (fun y => max (f y - a) 0) μ := by
      apply hi.mono' (by exact ((hc.sub continuous_const).max continuous_const).aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact (pt δ a (f x) hd).1
    refine ⟨MeasureTheory.integral_mono hm hi (fun x => (pt δ a (f x) hd).1), ?_,
      MeasureTheory.integral_nonneg (fun x => (le_max_right _ _).trans (pt δ a (f x) hd).1)⟩
    have hk : MeasureTheory.Integrable (fun _ : γ => δ*Real.log 2) μ := MeasureTheory.integrable_const _
    have hh := MeasureTheory.integral_mono hi (hm.add hk) (fun x => (pt δ a (f x) hd).2)
    simpa only [Pi.add_apply, MeasureTheory.integral_add hm hk, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul] using hh
  constructor
  · intro f hc hb δ hd a
    obtain ⟨he, -, htend, -⟩ := hα (fun y => P δ a (f y)) ((cp δ a hd).comp hc) (bd hb δ a hd)
    exact ⟨he, htend, jj hc hb δ a hd (hp hfinLim (hu ht0))⟩
  · intro β _ _ _ g hg f hc hb δ hd a
    have hmap {μ : MeasureTheory.Measure α} (h : MeasureTheory.IsProbabilityMeasure μ) :
        MeasureTheory.IsProbabilityMeasure (μ.map g) :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr h
    exact ⟨(hβ g hg (fun y => P δ a (f y)) ((cp δ a hd).comp hc) (bd hb δ a hd)).1,
      jj hc hb δ a hd (hmap (hp hfinLim (hu ht0)))⟩
