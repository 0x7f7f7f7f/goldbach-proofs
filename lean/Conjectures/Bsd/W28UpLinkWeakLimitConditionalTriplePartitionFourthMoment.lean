import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionFourthMoment : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a b c d : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 4) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 4) + 4 * (b - a) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 3) + 6 * (b - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 2) + 4 * (b - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 1) + (b - a) ^ 4) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 4) + 4 * (c - a) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 3) + 6 * (c - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 2) + 4 * (c - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 1) + (c - a) ^ 4)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 4) + 4 * (d - a) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 3) + 6 * (d - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 2) + 4 * (d - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 1) + (d - a) ^ 4) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 4) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 4)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2)) ∧ (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2)) ^ 2 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 4))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a b c d : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 4) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 4) + 4 * (b - a) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 3) + 6 * (b - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 2) + 4 * (b - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 1) + (b - a) ^ 4) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 4) + 4 * (c - a) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 3) + 6 * (c - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 2) + 4 * (c - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 1) + (c - a) ^ 4)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 4) + 4 * (d - a) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 3) + 6 * (d - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 2) + 4 * (d - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 1) + (d - a) ^ 4) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 4) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 4)) ∧ (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2)) ^ 2 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 4))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  have hBoundPow : ∀ {γ : Type} {f : γ → ℝ} (b : ℝ) (n : ℕ),
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |(f x - b) ^ n| ≤ C := by
    intro γ f b n hbound
    obtain ⟨Cf, hCf⟩ := hbound
    refine ⟨(max Cf 0 + |b|) ^ n, fun x => ?_⟩
    have h1 : |f x| ≤ max Cf 0 := le_trans (hCf x) (le_max_left Cf 0)
    have h2 : |f x - b| ≤ max Cf 0 + |b| :=
      le_trans (abs_sub (f x) b) (by linarith [h1])
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 n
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
  have hExpand : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μ : MeasureTheory.Measure γ} {f : γ → ℝ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → μ Set.univ = 1 →
      ∀ a b : ℝ, MeasureTheory.integral μ (fun y => (f y - a) ^ 4) =
        MeasureTheory.integral μ (fun y => (f y - b) ^ 4) +
          4 * (b - a) * MeasureTheory.integral μ (fun y => (f y - b) ^ 3) +
          6 * (b - a) ^ 2 * MeasureTheory.integral μ (fun y => (f y - b) ^ 2) +
          4 * (b - a) ^ 3 * MeasureTheory.integral μ (fun y => (f y - b) ^ 1) +
          (b - a) ^ 4 := by
    intro γ _ _ _ μ f hf hbound huniv a b
    have hfin : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
    have hint4 : MeasureTheory.Integrable (fun y => (f y - b) ^ 4) μ :=
      hIntBound ((hf.sub continuous_const).pow 4) (hBoundPow b 4 hbound) hfin
    have hint3 : MeasureTheory.Integrable (fun y => (f y - b) ^ 3) μ :=
      hIntBound ((hf.sub continuous_const).pow 3) (hBoundPow b 3 hbound) hfin
    have hint2 : MeasureTheory.Integrable (fun y => (f y - b) ^ 2) μ :=
      hIntBound ((hf.sub continuous_const).pow 2) (hBoundPow b 2 hbound) hfin
    have hint1 : MeasureTheory.Integrable (fun y => (f y - b) ^ 1) μ :=
      hIntBound ((hf.sub continuous_const).pow 1) (hBoundPow b 1 hbound) hfin
    have hreal : μ.real Set.univ = 1 := by
      rw [MeasureTheory.Measure.real, huniv, ENNReal.toReal_one]
    have hfun : (fun y => (f y - a) ^ 4) =
        fun y => (f y - b) ^ 4 + 4 * (b - a) * (f y - b) ^ 3 +
          6 * (b - a) ^ 2 * (f y - b) ^ 2 +
          4 * (b - a) ^ 3 * (f y - b) ^ 1 + (b - a) ^ 4 :=
      funext fun y => by ring
    have hint3c : MeasureTheory.Integrable
        (fun y => 4 * (b - a) * (f y - b) ^ 3) μ := hint3.const_mul _
    have hint2c : MeasureTheory.Integrable
        (fun y => 6 * (b - a) ^ 2 * (f y - b) ^ 2) μ := hint2.const_mul _
    have hint1c : MeasureTheory.Integrable
        (fun y => 4 * (b - a) ^ 3 * (f y - b) ^ 1) μ := hint1.const_mul _
    have hint43 : MeasureTheory.Integrable
        (fun y => (f y - b) ^ 4 + 4 * (b - a) * (f y - b) ^ 3) μ :=
      hint4.add hint3c
    have hint432 : MeasureTheory.Integrable
        (fun y => (f y - b) ^ 4 + 4 * (b - a) * (f y - b) ^ 3 +
          6 * (b - a) ^ 2 * (f y - b) ^ 2) μ := hint43.add hint2c
    have hint4321 : MeasureTheory.Integrable
        (fun y => (f y - b) ^ 4 + 4 * (b - a) * (f y - b) ^ 3 +
          6 * (b - a) ^ 2 * (f y - b) ^ 2 +
          4 * (b - a) ^ 3 * (f y - b) ^ 1) μ := hint432.add hint1c
    rw [hfun, MeasureTheory.integral_add hint4321
        (MeasureTheory.integrable_const _),
      MeasureTheory.integral_add hint432 hint1c,
      MeasureTheory.integral_add hint43 hint2c,
      MeasureTheory.integral_add hint4 hint3c,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, hreal]
    simp only [one_smul]
  have hKurt : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μ : MeasureTheory.Measure γ} {f : γ → ℝ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → μ Set.univ = 1 →
      ∀ a : ℝ, (MeasureTheory.integral μ (fun y => (f y - a) ^ 2)) ^ 2 ≤
        MeasureTheory.integral μ (fun y => (f y - a) ^ 4) := by
    intro γ _ _ _ μ f hf hbound huniv a
    have hfin : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
    have hint4 : MeasureTheory.Integrable (fun y => (f y - a) ^ 4) μ :=
      hIntBound ((hf.sub continuous_const).pow 4) (hBoundPow a 4 hbound) hfin
    have hint2 : MeasureTheory.Integrable (fun y => (f y - a) ^ 2) μ :=
      hIntBound ((hf.sub continuous_const).pow 2) (hBoundPow a 2 hbound) hfin
    have hreal : μ.real Set.univ = 1 := by
      rw [MeasureTheory.Measure.real, huniv, ENNReal.toReal_one]
    set m := MeasureTheory.integral μ (fun y => (f y - a) ^ 2) with hm
    have hnonneg : 0 ≤ MeasureTheory.integral μ
        (fun y => ((f y - a) ^ 2 - m) ^ 2) :=
      MeasureTheory.integral_nonneg_of_ae
        (Filter.Eventually.of_forall fun y => sq_nonneg _)
    have hfun : (fun y => ((f y - a) ^ 2 - m) ^ 2) =
        fun y => (f y - a) ^ 4 + (-(2 * m)) * (f y - a) ^ 2 + m ^ 2 :=
      funext fun y => by ring
    have hint2c : MeasureTheory.Integrable
        (fun y => (-(2 * m)) * (f y - a) ^ 2) μ := hint2.const_mul _
    have hint42 : MeasureTheory.Integrable
        (fun y => (f y - a) ^ 4 + (-(2 * m)) * (f y - a) ^ 2) μ :=
      hint4.add hint2c
    have heq : MeasureTheory.integral μ (fun y => ((f y - a) ^ 2 - m) ^ 2) =
        MeasureTheory.integral μ (fun y => (f y - a) ^ 4) - m ^ 2 := by
      rw [hfun, MeasureTheory.integral_add hint42
          (MeasureTheory.integrable_const _),
        MeasureTheory.integral_add hint4 hint2c,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const, hreal]
      simp only [one_smul]
      rw [← hm]
      ring
    linarith [hnonneg]
  have hIdent : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μU μT μR μQ : MeasureTheory.Measure γ}
      {wT wR wQ a b c d : ℝ} {f : γ → ℝ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      μT Set.univ = 1 → μR Set.univ = 1 → μQ Set.univ = 1 →
      MeasureTheory.integral μU (fun y => (f y - a) ^ 4) =
        (wT * MeasureTheory.integral μT (fun y => (f y - a) ^ 4) +
          wR * MeasureTheory.integral μR (fun y => (f y - a) ^ 4)) +
          wQ * MeasureTheory.integral μQ (fun y => (f y - a) ^ 4) →
      MeasureTheory.integral μU (fun y => (f y - a) ^ 4) =
        (wT * (MeasureTheory.integral μT (fun y => (f y - b) ^ 4) +
            4 * (b - a) * MeasureTheory.integral μT (fun y => (f y - b) ^ 3) +
            6 * (b - a) ^ 2 *
              MeasureTheory.integral μT (fun y => (f y - b) ^ 2) +
            4 * (b - a) ^ 3 *
              MeasureTheory.integral μT (fun y => (f y - b) ^ 1) +
            (b - a) ^ 4) +
          wR * (MeasureTheory.integral μR (fun y => (f y - c) ^ 4) +
            4 * (c - a) * MeasureTheory.integral μR (fun y => (f y - c) ^ 3) +
            6 * (c - a) ^ 2 *
              MeasureTheory.integral μR (fun y => (f y - c) ^ 2) +
            4 * (c - a) ^ 3 *
              MeasureTheory.integral μR (fun y => (f y - c) ^ 1) +
            (c - a) ^ 4)) +
          wQ * (MeasureTheory.integral μQ (fun y => (f y - d) ^ 4) +
            4 * (d - a) * MeasureTheory.integral μQ (fun y => (f y - d) ^ 3) +
            6 * (d - a) ^ 2 *
              MeasureTheory.integral μQ (fun y => (f y - d) ^ 2) +
            4 * (d - a) ^ 3 *
              MeasureTheory.integral μQ (fun y => (f y - d) ^ 1) +
            (d - a) ^ 4) := by
    intro γ _ _ _ μU μT μR μQ wT wR wQ a b c d f hf hbound hT hR hQ h
    rw [h, hExpand hf hbound hT a b, hExpand hf hbound hR a c,
      hExpand hf hbound hQ a d]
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
  obtain ⟨-, -, -, -, -, -, -, -, -, hβallT⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t ht ht0
  obtain ⟨-, -, -, -, -, -, -, -, -, hβallR⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      r hr hr0
  obtain ⟨-, -, -, -, -, -, -, -, -, hβallQ⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      q hq hq0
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
  have hα : (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a b c d : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 4) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 4) + 4 * (b - a) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 3) + 6 * (b - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 2) + 4 * (b - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 1) + (b - a) ^ 4) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 4) + 4 * (c - a) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 3) + 6 * (c - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 2) + 4 * (c - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 1) + (c - a) ^ 4)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 4) + 4 * (d - a) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 3) + 6 * (d - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 2) + 4 * (d - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 1) + (d - a) ^ 4) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 4) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 4)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2)) ∧ (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2)) ^ 2 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 4))) := by
    intro f hf hbound a b c d
    obtain ⟨hEqLim, -, hTend4, -⟩ :=
      hα48 (fun y => (f y - a) ^ 4)
        ((hf.sub continuous_const).pow 4) (hBoundPow a 4 hbound)
    obtain ⟨-, -, hTend2, -⟩ :=
      hα48 (fun y => (f y - a) ^ 2)
        ((hf.sub continuous_const).pow 2) (hBoundPow a 2 hbound)
    exact ⟨hIdent hf hbound hunivT hunivR hunivQ hEqLim, hTend4, hTend2,
      hKurt hf hbound hunivU a⟩
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a b c d : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 4) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 4) + 4 * (b - a) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 3) + 6 * (b - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 2) + 4 * (b - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 1) + (b - a) ^ 4) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 4) + 4 * (c - a) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 3) + 6 * (c - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 2) + 4 * (c - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 1) + (c - a) ^ 4)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 4) + 4 * (d - a) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 3) + 6 * (d - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 2) + 4 * (d - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 1) + (d - a) ^ 4) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 4) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 4)) ∧ (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2)) ^ 2 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 4))) := by
    intro β _ _ _ g hg f hf hbound a b c d
    obtain ⟨-, hunivβT, -, -, -⟩ := hβallT g hg
    obtain ⟨-, hunivβR, -, -, -⟩ := hβallR g hg
    obtain ⟨-, hunivβQ, -, -, -⟩ := hβallQ g hg
    obtain ⟨hEqLim, -, hTend4, -⟩ :=
      hβ48 g hg (fun y => (f y - a) ^ 4)
        ((hf.sub continuous_const).pow 4) (hBoundPow a 4 hbound)
    have hunivβU : ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
        (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact hunivU
    exact ⟨hIdent hf hbound hunivβT hunivβR hunivβQ hEqLim, hTend4,
      hKurt hf hbound hunivβU a⟩
  exact ⟨hα, hβ⟩
