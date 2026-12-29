import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionChebyshevTail : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, ∀ ε : ℝ, 0 < ε → (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a)^2)) ∧ (((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a)^2)) ∧ (((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a)^2)) ∧ (((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a)^2)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a)^2) = ((((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a)^2) + ((((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a)^2)) + ((((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a)^2)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a)^2) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a)^2))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, ∀ ε : ℝ, 0 < ε → ((((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a)^2)) ∧ ((((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a)^2)) ∧ ((((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a)^2)) ∧ ((((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) {y | ε ≤ |f y - a|}).toReal ≤ (ε^2)⁻¹ * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a)^2)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a)^2) = ((((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a)^2) + ((((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a)^2)) + ((((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a)^2))))))) := by
  intro ι U C _inst1 _inst2 E D _inst3 _inst4 _inst5 data F _inst6 _inst7 l m α _inst8 _inst9 _inst10 _inst11 X Y L M X2 Y2 L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t r q hd1 hd2 hd3 hct hcr hcq hmt hmr hmq
  -- Generic Chebyshev tail bound on any probability measure.
  have htail : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ]
      (μ : MeasureTheory.Measure γ) [MeasureTheory.IsProbabilityMeasure μ]
      (f : γ → ℝ), Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∀ a : ℝ, ∀ ε : ℝ, 0 < ε →
      (μ {y | ε ≤ |f y - a|}).toReal ≤
        (ε^2)⁻¹ * MeasureTheory.integral μ (fun y => (f y - a)^2) := by
    intro γ _i1 _i2 _i3 μ _iμ f hf hfb a ε hε
    obtain ⟨C, hC⟩ := hfb
    have hbound : ∀ y, |(f y - a)^2| ≤ (|C| + |a|)^2 := by
      intro y
      have h1 : |f y - a| ≤ |C| + |a| := by
        calc |f y - a| ≤ |f y| + |a| := abs_sub (f y) a
          _ ≤ |C| + |a| := by
              have : |f y| ≤ |C| := le_trans (hC y) (le_abs_self C)
              linarith
      calc |(f y - a)^2| = |f y - a|^2 := by rw [abs_pow]
        _ ≤ (|C| + |a|)^2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hint : MeasureTheory.Integrable (fun y => (f y - a)^2) μ :=
      MeasureTheory.Integrable.of_bound
        ((hf.sub continuous_const).pow 2).aestronglyMeasurable _
        (MeasureTheory.ae_of_all μ (fun y => by
          rw [Real.norm_eq_abs]; exact hbound y))
    have hsmeas : MeasurableSet {y | ε ≤ |f y - a|} :=
      measurableSet_le measurable_const
        ((hf.sub continuous_const).abs.measurable)
    have hmain : (μ {y | ε ≤ |f y - a|}).toReal * ε^2 ≤
        MeasureTheory.integral μ (fun y => (f y - a)^2) := by
      calc (μ {y | ε ≤ |f y - a|}).toReal * ε^2
          = ∫ _y in {y | ε ≤ |f y - a|}, ε^2 ∂μ := by
            rw [MeasureTheory.setIntegral_const]; simp only [MeasureTheory.Measure.real, smul_eq_mul]
        _ ≤ ∫ y in {y | ε ≤ |f y - a|}, (f y - a)^2 ∂μ := by
            apply MeasureTheory.setIntegral_mono_on
              (MeasureTheory.integrableOn_const) hint.integrableOn hsmeas
            intro y hy
            have hy' : ε ≤ |f y - a| := hy
            calc ε^2 ≤ |f y - a|^2 := pow_le_pow_left₀ hε.le hy' 2
              _ = (f y - a)^2 := by rw [sq_abs]
        _ ≤ MeasureTheory.integral μ (fun y => (f y - a)^2) :=
            MeasureTheory.setIntegral_le_integral hint
              (MeasureTheory.ae_of_all μ (fun y => sq_nonneg _))
    have hε2 : (0 : ℝ) < ε^2 := pow_pos hε 2
    calc (μ {y | ε ≤ |f y - a|}).toReal
        = (ε^2)⁻¹ * ((μ {y | ε ≤ |f y - a|}).toReal * ε^2) := by
          field_simp
      _ ≤ (ε^2)⁻¹ * MeasureTheory.integral μ (fun y => (f y - a)^2) :=
          mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hε2.le)
  have hsqcont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ]
      (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => (f y - a)^2) :=
    fun f hf a => (hf.sub continuous_const).pow 2
  have hsqbound : ∀ {γ : Type} (f : γ → ℝ), (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∀ a : ℝ, ∃ C' : ℝ, ∀ y, |(f y - a)^2| ≤ C' := by
    intro γ f hfb a
    obtain ⟨C, hC⟩ := hfb
    refine ⟨(|C| + |a|)^2, fun y => ?_⟩
    have h1 : |f y - a| ≤ |C| + |a| := by
      calc |f y - a| ≤ |f y| + |a| := abs_sub (f y) a
        _ ≤ |C| + |a| := by
            have : |f y| ≤ |C| := le_trans (hC y) (le_abs_self C)
            linarith
    calc |(f y - a)^2| = |f y - a|^2 := by rw [abs_pow]
      _ ≤ (|C| + |a|)^2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hnested := Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t t r q (Set.Subset.refl t) hd1 hd2 hd3 hct hct hcr hcq hmt hmr hmq
  have hcore := hnested.2.2
  have hcu : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r ∪ q) := (hct.union hcr).union hcq
  have hmu : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 := by
    intro hzero
    exact hmt (MeasureTheory.measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) hzero)
  have hprob : ∀ s, OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s →
      (M.law + M2.law) s ≠ 0 →
      MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) s)⁻¹ • (M.law + M2.law).restrict s) := by
    intro s hcs hms
    have hcond := Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hcs hms
    exact ⟨hcond.2.2.1⟩
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) := hprob _ hcu hmu
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) := hprob _ hct hmt
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) := hprob _ hcr hmr
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) := hprob _ hcq hmq
  refine ⟨?_, ?_⟩
  · intro f hf hfb a ε hε
    have hdecomp := hcore.1 (fun y => (f y - a)^2) (hsqcont f hf a) (hsqbound f hfb a)
    exact ⟨htail _ f hf hfb a ε hε, htail _ f hf hfb a ε hε,
      htail _ f hf hfb a ε hε, htail _ f hf hfb a ε hε,
      hdecomp.1, hdecomp.2.2.1⟩
  · intro β _instβ1 _instβ2 _instβ3 g hg f hf hfb a ε hε
    have hprobmap : ∀ s, OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) s →
        (M.law + M2.law) s ≠ 0 →
        MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) s)⁻¹ • (M.law + M2.law).restrict s).map g) := by
      intro s hcs hms
      haveI := hprob s hcs hms
      exact ⟨by rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
        Set.preimage_univ, MeasureTheory.measure_univ]⟩
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) := hprobmap _ hcu hmu
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) := hprobmap _ hct hmt
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) := hprobmap _ hcr hmr
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) := hprobmap _ hcq hmq
    have hdecomp := hcore.2 g hg (fun y => (f y - a)^2) (hsqcont f hf a) (hsqbound f hfb a)
    exact ⟨htail _ f hf hfb a ε hε, htail _ f hf hfb a ε hε,
      htail _ f hf hfb a ε hε, htail _ f hf hfb a ε hε, hdecomp.1⟩
