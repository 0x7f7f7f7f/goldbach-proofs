import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionCovarianceAmGm : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f h : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) * (h y - b)) ∧ |MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (h y - b) ^ 2)) / 2 ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - b)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - b))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) * (h y - b)) ∧ |MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) * (h y - b)) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) * (h y - b))))))) := by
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
  have hCS : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μ : MeasureTheory.Measure γ} {f h : γ → ℝ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      Continuous h → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      μ Set.univ = 1 → ∀ a b : ℝ,
      |MeasureTheory.integral μ (fun y => (f y - a) * (h y - b))| ≤
        (MeasureTheory.integral μ (fun y => (f y - a) ^ 2) +
          MeasureTheory.integral μ (fun y => (h y - b) ^ 2)) / 2 := by
    intro γ _ _ _ μ f h hf hboundf hh hboundh huniv a b
    have hfin : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
    have hintF : MeasureTheory.Integrable (fun y => (f y - a) ^ 2) μ :=
      hIntBound ((hf.sub continuous_const).pow 2) (hBoundPow a 2 hboundf) hfin
    have hintH : MeasureTheory.Integrable (fun y => (h y - b) ^ 2) μ :=
      hIntBound ((hh.sub continuous_const).pow 2) (hBoundPow b 2 hboundh) hfin
    have hintC : MeasureTheory.Integrable
        (fun y => (f y - a) * (h y - b)) μ :=
      hIntBound ((hf.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundProd a b hboundf hboundh) hfin
    set A := MeasureTheory.integral μ (fun y => (f y - a) ^ 2) with hA
    set B := MeasureTheory.integral μ (fun y => (h y - b) ^ 2) with hB
    set Cv := MeasureTheory.integral μ (fun y => (f y - a) * (h y - b)) with hCv
    have hA0 : 0 ≤ A := MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun y => sq_nonneg _)
    have hB0 : 0 ≤ B := MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun y => sq_nonneg _)
    have hquad : ∀ s : ℝ, 0 ≤ A + 2 * s * Cv + s ^ 2 * B := by
      intro s
      have hnonneg : 0 ≤ MeasureTheory.integral μ
          (fun y => ((f y - a) + s * (h y - b)) ^ 2) :=
        MeasureTheory.integral_nonneg_of_ae
          (Filter.Eventually.of_forall fun y => sq_nonneg _)
      have hfun : (fun y => ((f y - a) + s * (h y - b)) ^ 2) =
          fun y => (f y - a) ^ 2 + (2 * s) * ((f y - a) * (h y - b)) +
            (s ^ 2) * (h y - b) ^ 2 :=
        funext fun y => by ring
      have hintCc : MeasureTheory.Integrable
          (fun y => (2 * s) * ((f y - a) * (h y - b))) μ :=
        hintC.const_mul _
      have hintHc : MeasureTheory.Integrable
          (fun y => (s ^ 2) * (h y - b) ^ 2) μ := hintH.const_mul _
      have hintFC : MeasureTheory.Integrable
          (fun y => (f y - a) ^ 2 + (2 * s) * ((f y - a) * (h y - b))) μ :=
        hintF.add hintCc
      have heq : MeasureTheory.integral μ
            (fun y => ((f y - a) + s * (h y - b)) ^ 2) =
          A + 2 * s * Cv + s ^ 2 * B := by
        rw [hfun, MeasureTheory.integral_add hintFC hintHc,
          MeasureTheory.integral_add hintF hintCc,
          MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, ← hA, ← hB, ← hCv]
      linarith [hnonneg]
    have hsq : Cv ^ 2 ≤ A * B := by
      by_cases hBpos : 0 < B
      · have h := hquad (-Cv / B)
        have hBne : B ≠ 0 := ne_of_gt hBpos
        field_simp at h
        nlinarith [h, hBpos]
      · have hBeq : B = 0 := le_antisymm (le_of_not_gt hBpos) hB0
        have hCv0 : Cv = 0 := by
          by_contra hne
          have h := hquad (-(A + 1) / (2 * Cv))
          rw [hBeq] at h
          have h2 : A + 2 * (-(A + 1) / (2 * Cv)) * Cv +
              (-(A + 1) / (2 * Cv)) ^ 2 * 0 = -1 := by
            field_simp
            ring
          linarith [h]
        rw [hCv0, hBeq]
        simp
    have hAB : A * B ≤ ((A + B) / 2) ^ 2 := by
      nlinarith [sq_nonneg (A - B)]
    have hle : Cv ^ 2 ≤ ((A + B) / 2) ^ 2 := le_trans hsq hAB
    have hnn : (0 : ℝ) ≤ (A + B) / 2 := by linarith [hA0, hB0]
    rw [abs_le]
    constructor <;> nlinarith [hle, hnn, sq_nonneg (Cv - (A + B) / 2),
      sq_nonneg (Cv + (A + B) / 2)]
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
  have hα : (∀ f h : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) * (h y - b)) ∧ |MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) ^ 2) + MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (h y - b) ^ 2)) / 2 ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - b)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - b))))) := by
    intro f h hf hboundf hh hboundh a b
    obtain ⟨hEqLim, -, hTend, -⟩ :=
      hα48 (fun y => (f y - a) * (h y - b))
        ((hf.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundProd a b hboundf hboundh)
    exact ⟨hEqLim, hCS hf hboundf hh hboundh hunivU a b,
      hCS hf hboundf hh hboundh hunivT a b,
      hCS hf hboundf hh hboundh hunivR a b,
      hCS hf hboundf hh hboundh hunivQ a b, hTend⟩
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) * (h y - b)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) * (h y - b)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) * (h y - b))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) * (h y - b)) ∧ |MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ |MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) * (h y - b))| ≤ (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) ^ 2) + MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (h y - b) ^ 2)) / 2 ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) * (h y - b)) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) * (h y - b))))) := by
    intro β _ _ _ g hg f h hf hboundf hh hboundh a b
    obtain ⟨-, hunivβT, -, -, -⟩ := hβallT g hg
    obtain ⟨-, hunivβR, -, -, -⟩ := hβallR g hg
    obtain ⟨-, hunivβQ, -, -, -⟩ := hβallQ g hg
    obtain ⟨hEqLim, -, hTend, -⟩ :=
      hβ48 g hg (fun y => (f y - a) * (h y - b))
        ((hf.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundProd a b hboundf hboundh)
    have hunivβU : ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ •
        (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact hunivU
    exact ⟨hEqLim, hCS hf hboundf hh hboundh hunivβU a b,
      hCS hf hboundf hh hboundh hunivβT a b,
      hCS hf hboundf hh hboundh hunivβR a b,
      hCS hf hboundf hh hboundh hunivβQ a b, hTend⟩
  exact ⟨hα, hβ⟩
