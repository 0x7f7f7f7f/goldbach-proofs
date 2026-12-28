import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionCovarianceBilinear : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f1 f2 h : α → ℝ, Continuous f1 → (∃ C : ℝ, ∀ x, |f1 x| ≤ C) → Continuous f2 → (∃ C : ℝ, ∀ x, |f2 x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a1 a2 b u v : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (u * (h y - b) + v * (f2 y - a2))) = u * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (f2 y - a2)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f1 f2 h : β → ℝ, Continuous f1 → (∃ C : ℝ, ∀ x, |f1 x| ≤ C) → Continuous f2 → (∃ C : ℝ, ∀ x, |f2 x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a1 a2 b u v : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)))))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  have hBoundProd : ∀ {γ : Type} {f h : γ → ℝ} (a b : ℝ),
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |(f x - a) * (h x - b)| ≤ C := by
    intro γ f h a b hboundf hboundh
    obtain ⟨Cf, hCf⟩ := hboundf
    obtain ⟨Ch, hCh⟩ := hboundh
    refine ⟨(max Cf 0 + |a|) * (max Ch 0 + |b|), fun x => ?_⟩
    have h1 : |f x - a| ≤ max Cf 0 + |a| :=
      le_trans (abs_sub (f x) a)
        (by linarith [le_trans (hCf x) (le_max_left Cf 0)])
    have h2 : |h x - b| ≤ max Ch 0 + |b| :=
      le_trans (abs_sub (h x) b)
        (by linarith [le_trans (hCh x) (le_max_left Ch 0)])
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _)
      (by positivity)
  have hBoundComb : ∀ {γ : Type} {f1 f2 h : γ → ℝ} (a1 a2 b u v : ℝ),
      (∃ C : ℝ, ∀ x : γ, |f1 x| ≤ C) →
      (∃ C : ℝ, ∀ x : γ, |f2 x| ≤ C) →
      (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ,
        |(u * (f1 x - a1) + v * (f2 x - a2)) * (h x - b)| ≤ C := by
    intro γ f1 f2 h a1 a2 b u v hbound1 hbound2 hboundh
    obtain ⟨C1, hC1⟩ := hbound1
    obtain ⟨C2, hC2⟩ := hbound2
    obtain ⟨Ch, hCh⟩ := hboundh
    refine ⟨(|u| * (max C1 0 + |a1|) + |v| * (max C2 0 + |a2|)) *
      (max Ch 0 + |b|), fun x => ?_⟩
    have h1 : |f1 x - a1| ≤ max C1 0 + |a1| :=
      le_trans (abs_sub (f1 x) a1)
        (by linarith [le_trans (hC1 x) (le_max_left C1 0)])
    have h2 : |f2 x - a2| ≤ max C2 0 + |a2| :=
      le_trans (abs_sub (f2 x) a2)
        (by linarith [le_trans (hC2 x) (le_max_left C2 0)])
    have hh : |h x - b| ≤ max Ch 0 + |b| :=
      le_trans (abs_sub (h x) b)
        (by linarith [le_trans (hCh x) (le_max_left Ch 0)])
    have hsum : |u * (f1 x - a1) + v * (f2 x - a2)| ≤
        |u| * (max C1 0 + |a1|) + |v| * (max C2 0 + |a2|) := by
      calc |u * (f1 x - a1) + v * (f2 x - a2)|
          ≤ |u * (f1 x - a1)| + |v * (f2 x - a2)| := abs_add_le _ _
        _ = |u| * |f1 x - a1| + |v| * |f2 x - a2| := by
            rw [abs_mul, abs_mul]
        _ ≤ |u| * (max C1 0 + |a1|) + |v| * (max C2 0 + |a2|) := by
            have e1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
            have e2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg v)
            linarith
    rw [abs_mul]
    exact mul_le_mul hsum hh (abs_nonneg _) (by positivity)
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
  have hLin : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μ : MeasureTheory.Measure γ} {f1 f2 h : γ → ℝ},
      Continuous f1 → (∃ C : ℝ, ∀ x : γ, |f1 x| ≤ C) →
      Continuous f2 → (∃ C : ℝ, ∀ x : γ, |f2 x| ≤ C) →
      Continuous h → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      MeasureTheory.IsFiniteMeasure μ → ∀ a1 a2 b u v : ℝ,
      MeasureTheory.integral μ
          (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) =
        u * MeasureTheory.integral μ (fun y => (f1 y - a1) * (h y - b)) +
          v * MeasureTheory.integral μ (fun y => (f2 y - a2) * (h y - b)) ∧
      MeasureTheory.integral μ
          (fun y => (f1 y - a1) * (u * (h y - b) + v * (f2 y - a2))) =
        u * MeasureTheory.integral μ (fun y => (f1 y - a1) * (h y - b)) +
          v * MeasureTheory.integral μ
            (fun y => (f1 y - a1) * (f2 y - a2)) := by
    intro γ _ _ _ μ f1 f2 h hf1 hbound1 hf2 hbound2 hh hboundh hfin
      a1 a2 b u v
    have hint1 : MeasureTheory.Integrable
        (fun y => (f1 y - a1) * (h y - b)) μ :=
      hIntBound ((hf1.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundProd a1 b hbound1 hboundh) hfin
    have hint2 : MeasureTheory.Integrable
        (fun y => (f2 y - a2) * (h y - b)) μ :=
      hIntBound ((hf2.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundProd a2 b hbound2 hboundh) hfin
    have hint12 : MeasureTheory.Integrable
        (fun y => (f1 y - a1) * (f2 y - a2)) μ :=
      hIntBound ((hf1.sub continuous_const).mul (hf2.sub continuous_const))
        (hBoundProd a1 a2 hbound1 hbound2) hfin
    constructor
    · have hfun : (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) *
            (h y - b)) =
          fun y => u * ((f1 y - a1) * (h y - b)) +
            v * ((f2 y - a2) * (h y - b)) :=
        funext fun y => by ring
      rw [hfun, MeasureTheory.integral_add (hint1.const_mul u)
        (hint2.const_mul v), MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    · have hfun : (fun y => (f1 y - a1) *
            (u * (h y - b) + v * (f2 y - a2))) =
          fun y => u * ((f1 y - a1) * (h y - b)) +
            v * ((f1 y - a1) * (f2 y - a2)) :=
        funext fun y => by ring
      rw [hfun, MeasureTheory.integral_add (hint1.const_mul u)
        (hint12.const_mul v), MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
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
  have hα : (∀ f1 f2 h : α → ℝ, Continuous f1 → (∃ C : ℝ, ∀ x, |f1 x| ≤ C) → Continuous f2 → (∃ C : ℝ, ∀ x, |f2 x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a1 a2 b u v : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (u * (h y - b) + v * (f2 y - a2))) = u * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f1 y - a1) * (f2 y - a2)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))))) := by
    intro f1 f2 h hf1 hbound1 hf2 hbound2 hh hboundh a1 a2 b u v
    obtain ⟨hEqLim, -, hTend, -⟩ :=
      hα48 (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))
        (((continuous_const.mul (hf1.sub continuous_const)).add
          (continuous_const.mul (hf2.sub continuous_const))).mul
          (hh.sub continuous_const))
        (hBoundComb a1 a2 b u v hbound1 hbound2 hboundh)
    have hfinU : MeasureTheory.IsFiniteMeasure
        (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
          (M.law + M2.law).restrict (t ∪ r ∪ q)) :=
      ⟨by rw [hunivU]; exact ENNReal.one_lt_top⟩
    have hfinT : MeasureTheory.IsFiniteMeasure
        (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) :=
      ⟨by rw [hunivT]; exact ENNReal.one_lt_top⟩
    have hfinR : MeasureTheory.IsFiniteMeasure
        (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) :=
      ⟨by rw [hunivR]; exact ENNReal.one_lt_top⟩
    have hfinQ : MeasureTheory.IsFiniteMeasure
        (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) :=
      ⟨by rw [hunivQ]; exact ENNReal.one_lt_top⟩
    obtain ⟨hUlin, hUsec⟩ := hLin hf1 hbound1 hf2 hbound2 hh hboundh
      hfinU a1 a2 b u v
    obtain ⟨hTlin, -⟩ := hLin hf1 hbound1 hf2 hbound2 hh hboundh
      hfinT a1 a2 b u v
    obtain ⟨hRlin, -⟩ := hLin hf1 hbound1 hf2 hbound2 hh hboundh
      hfinR a1 a2 b u v
    obtain ⟨hQlin, -⟩ := hLin hf1 hbound1 hf2 hbound2 hh hboundh
      hfinQ a1 a2 b u v
    exact ⟨hUlin, hTlin, hRlin, hQlin, hUsec, hEqLim, hTend⟩
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f1 f2 h : β → ℝ, Continuous f1 → (∃ C : ℝ, ∀ x, |f1 x| ≤ C) → Continuous f2 → (∃ C : ℝ, ∀ x, |f2 x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a1 a2 b u v : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = u * MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f1 y - a1) * (h y - b)) + v * MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f2 y - a2) * (h y - b)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b)) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))))) := by
    intro β _ _ _ g hg f1 f2 h hf1 hbound1 hf2 hbound2 hh hboundh a1 a2 b u v
    obtain ⟨hEqLim, -, hTend, -⟩ :=
      hβ48 g hg (fun y => (u * (f1 y - a1) + v * (f2 y - a2)) * (h y - b))
        (((continuous_const.mul (hf1.sub continuous_const)).add
          (continuous_const.mul (hf2.sub continuous_const))).mul
          (hh.sub continuous_const))
        (hBoundComb a1 a2 b u v hbound1 hbound2 hboundh)
    have hunivβU : ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
        (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact hunivU
    have hfinU : MeasureTheory.IsFiniteMeasure
        ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
          (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) :=
      ⟨by rw [hunivβU]; exact ENNReal.one_lt_top⟩
    obtain ⟨hUlin, -⟩ := hLin hf1 hbound1 hf2 hbound2 hh hboundh
      hfinU a1 a2 b u v
    exact ⟨hUlin, hEqLim, hTend⟩
  exact ⟨hα, hβ⟩
