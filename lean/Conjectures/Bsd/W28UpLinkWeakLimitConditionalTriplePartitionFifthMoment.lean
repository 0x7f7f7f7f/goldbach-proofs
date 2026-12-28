import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

-- Based on the three-cell conditional moment argument in W28UpLinkWeakLimitConditionalTriplePartitionThirdMoment (Goldbach Proofs, Apache-2.0).
-- Expand the fifth power and use the integral limit at exponents five and three.
set_option maxHeartbeats 4000000 in
theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionFifthMoment : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a b c d : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 5) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 5) + 5 * (b - a) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 4) + 10 * (b - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 3) + 10 * (b - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 2) + 5 * (b - a) ^ 4 * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) ^ 1) + (b - a) ^ 5) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 5) + 5 * (c - a) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 4) + 10 * (c - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 3) + 10 * (c - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 2) + 5 * (c - a) ^ 4 * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) ^ 1) + (c - a) ^ 5)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 5) + 5 * (d - a) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 4) + 10 * (d - a) ^ 2 * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 3) + 10 * (d - a) ^ 3 * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 2) + 5 * (d - a) ^ 4 * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) ^ 1) + (d - a) ^ 5) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 5) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 5)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 3) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 3)))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a b c d : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 5) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 5) + 5 * (b - a) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 4) + 10 * (b - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 3) + 10 * (b - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 2) + 5 * (b - a) ^ 4 * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) ^ 1) + (b - a) ^ 5) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 5) + 5 * (c - a) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 4) + 10 * (c - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 3) + 10 * (c - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 2) + 5 * (c - a) ^ 4 * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) ^ 1) + (c - a) ^ 5)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 5) + 5 * (d - a) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 4) + 10 * (d - a) ^ 2 * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 3) + 10 * (d - a) ^ 3 * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 2) + 5 * (d - a) ^ 4 * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) ^ 1) + (d - a) ^ 5) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 5) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 5))))))) := by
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
      ∀ a b : ℝ, MeasureTheory.integral μ (fun y => (f y - a) ^ 5) =
        MeasureTheory.integral μ (fun y => (f y - b) ^ 5) +
        5 * (b - a) * MeasureTheory.integral μ (fun y => (f y - b) ^ 4) +
        10 * (b - a) ^ 2 * MeasureTheory.integral μ (fun y => (f y - b) ^ 3) +
        10 * (b - a) ^ 3 * MeasureTheory.integral μ (fun y => (f y - b) ^ 2) +
        5 * (b - a) ^ 4 * MeasureTheory.integral μ (fun y => (f y - b) ^ 1) + (b - a) ^ 5 := by
    intro γ _ _ _ μ f hf hbound huniv a b
    have hfin : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
    have hint5 : MeasureTheory.Integrable (fun y => (f y - b) ^ 5) μ :=
      hIntBound ((hf.sub continuous_const).pow 5) (hBoundPow b 5 hbound) hfin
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
    have hfun : (fun y => (f y - a) ^ 5) =
        fun y => (f y - b) ^ 5 + 5 * (b - a) * (f y - b) ^ 4 + 10 * (b - a) ^ 2 * (f y - b) ^ 3 + 10 * (b - a) ^ 3 * (f y - b) ^ 2 + 5 * (b - a) ^ 4 * (f y - b) ^ 1 + (b - a) ^ 5 := funext fun y => by ring
    have c4 : MeasureTheory.Integrable (fun y => 5 * (b - a) * (f y - b) ^ 4) μ := hint4.const_mul _
    have e4 : MeasureTheory.Integrable (fun y => (f y - b) ^ 5 + 5 * (b - a) * (f y - b) ^ 4) μ := hint5.add c4
    have c3 : MeasureTheory.Integrable (fun y => 10 * (b - a) ^ 2 * (f y - b) ^ 3) μ := hint3.const_mul _
    have e3 : MeasureTheory.Integrable (fun y => (f y - b) ^ 5 + 5 * (b - a) * (f y - b) ^ 4 + 10 * (b - a) ^ 2 * (f y - b) ^ 3) μ := e4.add c3
    have c2 : MeasureTheory.Integrable (fun y => 10 * (b - a) ^ 3 * (f y - b) ^ 2) μ := hint2.const_mul _
    have e2 : MeasureTheory.Integrable (fun y => (f y - b) ^ 5 + 5 * (b - a) * (f y - b) ^ 4 + 10 * (b - a) ^ 2 * (f y - b) ^ 3 + 10 * (b - a) ^ 3 * (f y - b) ^ 2) μ := e3.add c2
    have c1 : MeasureTheory.Integrable (fun y => 5 * (b - a) ^ 4 * (f y - b) ^ 1) μ := hint1.const_mul _
    have e1 : MeasureTheory.Integrable (fun y => (f y - b) ^ 5 + 5 * (b - a) * (f y - b) ^ 4 + 10 * (b - a) ^ 2 * (f y - b) ^ 3 + 10 * (b - a) ^ 3 * (f y - b) ^ 2 + 5 * (b - a) ^ 4 * (f y - b) ^ 1) μ := e2.add c1
    rw [hfun, MeasureTheory.integral_add e1 (MeasureTheory.integrable_const _),
      MeasureTheory.integral_add e2 c1, MeasureTheory.integral_add e3 c2,
      MeasureTheory.integral_add e4 c3, MeasureTheory.integral_add hint5 c4,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, hreal]
    simp only [one_smul]
  intro t r q hdtr hdtq hdrq ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hα48, hβ48⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t t r q le_rfl hdtr hdtq hdrq ht ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hunivT, hunivEachT, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 t ht ht0
  obtain ⟨-, -, hunivR, hunivEachR, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 r hr hr0
  obtain ⟨-, -, hunivQ, hunivEachQ, -⟩ :=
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
  constructor
  · intro f hf hbound a b c d
    obtain ⟨eq5, -, lim5, -⟩ := hα48 (fun y => (f y - a) ^ 5)
      ((hf.sub continuous_const).pow 5) (hBoundPow a 5 hbound)
    obtain ⟨-, -, lim3, -⟩ := hα48 (fun y => (f y - a) ^ 3)
      ((hf.sub continuous_const).pow 3) (hBoundPow a 3 hbound)
    refine ⟨?_, lim5, lim3⟩
    rw [eq5, hExpand hf hbound hunivT a b, hExpand hf hbound hunivR a c,
      hExpand hf hbound hunivQ a d]
  · intro β _ _ _ g hg f hf hbound a b c d
    obtain ⟨-, hunivβT, -, -, -⟩ := hβallT g hg
    obtain ⟨-, hunivβR, -, -, -⟩ := hβallR g hg
    obtain ⟨-, hunivβQ, -, -, -⟩ := hβallQ g hg
    obtain ⟨eq5, -, lim5, -⟩ := hβ48 g hg (fun y => (f y - a) ^ 5)
      ((hf.sub continuous_const).pow 5) (hBoundPow a 5 hbound)
    refine ⟨?_, lim5⟩
    rw [eq5, hExpand hf hbound hunivβT a b, hExpand hf hbound hunivβR a c,
      hExpand hf hbound hunivβQ a d]
