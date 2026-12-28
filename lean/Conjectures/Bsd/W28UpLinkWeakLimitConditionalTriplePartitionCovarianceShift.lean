import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionCovarianceShift : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f h : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b u v : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - (a + u)) * (h y - (b + v))) = MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => f y - a) + u * v ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - (a + u)) * (h y - (b + v))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => f y - a) + u * v) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => f y - a) + u * v)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => f y - a) + u * v) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - (a + u)) * (h y - (b + v))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - (a + u)) * (h y - (b + v)))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => f y - a) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => f y - a)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => h y - b) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => h y - b)))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b u v : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - (a + u)) * (h y - (b + v))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => h y - b) - v * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => f y - a) + u * v) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => h y - b) - v * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => f y - a) + u * v)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => h y - b) - v * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => f y - a) + u * v) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - (a + u)) * (h y - (b + v))) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - (a + u)) * (h y - (b + v)))))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  have hBoundCent : ∀ {γ : Type} {f : γ → ℝ} (b : ℝ),
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : γ, |f x - b| ≤ C := by
    intro γ f b hbound
    obtain ⟨Cf, hCf⟩ := hbound
    refine ⟨max Cf 0 + |b|, by positivity, fun x => ?_⟩
    have h1 : |f x| ≤ max Cf 0 := le_trans (hCf x) (le_max_left Cf 0)
    exact le_trans (abs_sub (f x) b) (by linarith [h1])
  have hBoundCov : ∀ {γ : Type} {f h : γ → ℝ} (p q : ℝ),
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |(f x - p) * (h x - q)| ≤ C := by
    intro γ f h p q hfbound hhbound
    obtain ⟨Cf, hCf0, hCf⟩ := hBoundCent p hfbound
    obtain ⟨Ch, hCh0, hCh⟩ := hBoundCent q hhbound
    refine ⟨Cf * Ch, fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hCf x) (hCh x) (abs_nonneg _) hCf0
  have hIntBound : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {f : γ → ℝ} {μ : MeasureTheory.Measure γ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      MeasureTheory.IsFiniteMeasure μ → MeasureTheory.Integrable f μ := by
    intro γ _ _ _ f μ hf hbound hfin
    obtain ⟨C, hC⟩ := hbound
    haveI := hfin
    exact MeasureTheory.Integrable.of_bound hf.measurable.aestronglyMeasurable
      (max C 0) (Filter.Eventually.of_forall
        (fun x => le_trans (hC x) (le_max_left C 0)))
  have hShift : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μ : MeasureTheory.Measure γ} {f h : γ → ℝ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      Continuous h → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      μ Set.univ = 1 → ∀ a b u v : ℝ,
      MeasureTheory.integral μ (fun y => (f y - (a + u)) * (h y - (b + v))) =
        MeasureTheory.integral μ (fun y => (f y - a) * (h y - b)) -
          u * MeasureTheory.integral μ (fun y => h y - b) -
          v * MeasureTheory.integral μ (fun y => f y - a) + u * v := by
    intro γ _ _ _ μ f h hf hfbound hh hhbound huniv a b u v
    have hfin : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
    have hintCov : MeasureTheory.Integrable
        (fun y => (f y - a) * (h y - b)) μ :=
      hIntBound ((hf.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundCov a b hfbound hhbound) hfin
    have hintH : MeasureTheory.Integrable (fun y => h y - b) μ := by
      obtain ⟨C, -, hC⟩ := hBoundCent b hhbound
      exact hIntBound (hh.sub continuous_const) ⟨C, hC⟩ hfin
    have hintF : MeasureTheory.Integrable (fun y => f y - a) μ := by
      obtain ⟨C, -, hC⟩ := hBoundCent a hfbound
      exact hIntBound (hf.sub continuous_const) ⟨C, hC⟩ hfin
    have hreal : μ.real Set.univ = 1 := by
      rw [MeasureTheory.Measure.real, huniv, ENNReal.toReal_one]
    have hfun : (fun y => (f y - (a + u)) * (h y - (b + v))) =
        fun y => (f y - a) * (h y - b) + (-u) * (h y - b) +
          (-v) * (f y - a) + u * v :=
      funext fun y => by ring
    have hintHc : MeasureTheory.Integrable
        (fun y => (-u) * (h y - b)) μ := hintH.const_mul _
    have hintFc : MeasureTheory.Integrable
        (fun y => (-v) * (f y - a)) μ := hintF.const_mul _
    have hintCH : MeasureTheory.Integrable
        (fun y => (f y - a) * (h y - b) + (-u) * (h y - b)) μ :=
      hintCov.add hintHc
    have hintCHF : MeasureTheory.Integrable
        (fun y => (f y - a) * (h y - b) + (-u) * (h y - b) +
          (-v) * (f y - a)) μ := hintCH.add hintFc
    rw [hfun, MeasureTheory.integral_add hintCHF
        (MeasureTheory.integrable_const _),
      MeasureTheory.integral_add hintCH hintFc,
      MeasureTheory.integral_add hintCov hintHc,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, hreal]
    simp only [one_smul]
    ring
  have hIdent : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μU μT μR μQ : MeasureTheory.Measure γ}
      {wT wR wQ a b u v : ℝ} {f h : γ → ℝ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      Continuous h → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      μT Set.univ = 1 → μR Set.univ = 1 → μQ Set.univ = 1 →
      MeasureTheory.integral μU
          (fun y => (f y - (a + u)) * (h y - (b + v))) =
        (wT * MeasureTheory.integral μT
            (fun y => (f y - (a + u)) * (h y - (b + v))) +
          wR * MeasureTheory.integral μR
            (fun y => (f y - (a + u)) * (h y - (b + v)))) +
          wQ * MeasureTheory.integral μQ
            (fun y => (f y - (a + u)) * (h y - (b + v))) →
      MeasureTheory.integral μU
          (fun y => (f y - (a + u)) * (h y - (b + v))) =
        (wT * (MeasureTheory.integral μT (fun y => (f y - a) * (h y - b)) -
            u * MeasureTheory.integral μT (fun y => h y - b) -
            v * MeasureTheory.integral μT (fun y => f y - a) + u * v) +
          wR * (MeasureTheory.integral μR (fun y => (f y - a) * (h y - b)) -
            u * MeasureTheory.integral μR (fun y => h y - b) -
            v * MeasureTheory.integral μR (fun y => f y - a) + u * v)) +
          wQ * (MeasureTheory.integral μQ (fun y => (f y - a) * (h y - b)) -
            u * MeasureTheory.integral μQ (fun y => h y - b) -
            v * MeasureTheory.integral μQ (fun y => f y - a) + u * v) := by
    intro γ _ _ _ μU μT μR μQ wT wR wQ a b u v f h hf hfbound hh hhbound
      hT hR hQ hdecomp
    rw [hdecomp, hShift hf hfbound hh hhbound hT a b u v,
      hShift hf hfbound hh hhbound hR a b u v,
      hShift hf hfbound hh hhbound hQ a b u v]
  intro t r q hdtr hdtq hdrq ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hα48, hβ48⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t t r q le_rfl hdtr hdtq hdrq ht ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hunivT, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t ht ht0
  obtain ⟨-, -, hunivR, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 r hr hr0
  obtain ⟨-, -, hunivQ, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 q hq hq0
  have hfinM : MeasureTheory.IsFiniteMeasure M.law :=
    ⟨by rw [M.law_apply MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hfinM2 : MeasureTheory.IsFiniteMeasure M2.law :=
    ⟨by rw [M2.law_apply MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hfinSum : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := by
    haveI := hfinM
    haveI := hfinM2
    infer_instance
  have hU0 : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 := fun h =>
    ht0 (MeasureTheory.measure_mono_null
      (Set.subset_union_left.trans Set.subset_union_left) h)
  have hunivU : (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
      (M.law + M2.law).restrict (t ∪ r ∪ q)) Set.univ = 1 := by
    haveI := hfinSum
    rw [MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hU0 (MeasureTheory.measure_ne_top _ _)
  have hα : (∀ f h : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b u v : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - (a + u)) * (h y - (b + v))) = MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => f y - a) + u * v ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - (a + u)) * (h y - (b + v))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => f y - a) + u * v) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => f y - a) + u * v)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => h y - b) - v * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => f y - a) + u * v) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - (a + u)) * (h y - (b + v))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - (a + u)) * (h y - (b + v)))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => f y - a) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => f y - a)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => h y - b) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => h y - b)))) := by
    intro f h hf hfbound hh hhbound a b u v
    obtain ⟨hEqLim, -, hTendCov, -⟩ :=
      hα48 (fun y => (f y - (a + u)) * (h y - (b + v)))
        ((hf.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundCov (a + u) (b + v) hfbound hhbound)
    obtain ⟨-, -, hTendF, -⟩ :=
      hα48 (fun y => f y - a) (hf.sub continuous_const)
        (by obtain ⟨C, -, hC⟩ := hBoundCent a hfbound; exact ⟨C, hC⟩)
    obtain ⟨-, -, hTendH, -⟩ :=
      hα48 (fun y => h y - b) (hh.sub continuous_const)
        (by obtain ⟨C, -, hC⟩ := hBoundCent b hhbound; exact ⟨C, hC⟩)
    exact ⟨hShift hf hfbound hh hhbound hunivU a b u v,
      hIdent hf hfbound hh hhbound hunivT hunivR hunivQ hEqLim,
      hTendCov, hTendF, hTendH⟩
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b u v : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - (a + u)) * (h y - (b + v))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => h y - b) - v * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => f y - a) + u * v) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => h y - b) - v * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => f y - a) + u * v)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) * (h y - b)) - u * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => h y - b) - v * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => f y - a) + u * v) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - (a + u)) * (h y - (b + v))) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - (a + u)) * (h y - (b + v)))))) := by
    intro β _ _ _ g hg f h hf hfbound hh hhbound a b u v
    obtain ⟨hEqLim, -, hTendCov, -⟩ :=
      hβ48 g hg (fun y => (f y - (a + u)) * (h y - (b + v)))
        ((hf.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundCov (a + u) (b + v) hfbound hhbound)
    have hunivβT : ((((M.law + M2.law) t)⁻¹ •
        (M.law + M2.law).restrict t).map g) Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact hunivT
    have hunivβR : ((((M.law + M2.law) r)⁻¹ •
        (M.law + M2.law).restrict r).map g) Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact hunivR
    have hunivβQ : ((((M.law + M2.law) q)⁻¹ •
        (M.law + M2.law).restrict q).map g) Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact hunivQ
    exact ⟨hIdent hf hfbound hh hhbound hunivβT hunivβR hunivβQ hEqLim,
      hTendCov⟩
  exact ⟨hα, hβ⟩
