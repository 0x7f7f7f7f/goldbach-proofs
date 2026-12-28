import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionCoFourthMoment : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f h : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2 * (h y - b) ^ 2) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 2 * (h y - b) ^ 2) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2))))) := by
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
  have hBoundCo : ∀ {γ : Type} {f h : γ → ℝ} (a b : ℝ),
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |(f x - a) ^ 2 * (h x - b) ^ 2| ≤ C := by
    intro γ f h a b hfbound hhbound
    obtain ⟨Cf, hCf0, hCf⟩ := hBoundCent a hfbound
    obtain ⟨Ch, hCh0, hCh⟩ := hBoundCent b hhbound
    refine ⟨Cf ^ 2 * Ch ^ 2, fun x => ?_⟩
    have hsqf : (f x - a) ^ 2 ≤ Cf ^ 2 :=
      sq_le_sq' (abs_le.mp (hCf x)).1 (abs_le.mp (hCf x)).2
    have hsqh : (h x - b) ^ 2 ≤ Ch ^ 2 :=
      sq_le_sq' (abs_le.mp (hCh x)).1 (abs_le.mp (hCh x)).2
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul hsqf hsqh (sq_nonneg _) (sq_nonneg _)
  have hNonneg : ∀ {γ : Type} [MeasurableSpace γ]
      {μ : MeasureTheory.Measure γ} {f h : γ → ℝ} (a b : ℝ),
      0 ≤ MeasureTheory.integral μ
        (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) := by
    intro γ _ μ f h a b
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall
        (fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  intro t r q hdtr hdtq hdrq ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hα48, hβ48⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t t r q le_rfl hdtr hdtq hdrq ht ht hr hq ht0 hr0 hq0
  have hα : (∀ f h : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2 * (h y - b) ^ 2) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2))) := by
    intro f h hf hfbound hh hhbound a b
    obtain ⟨hEqLim, -, hTend, -⟩ :=
      hα48 (fun y => (f y - a) ^ 2 * (h y - b) ^ 2)
        (((hf.sub continuous_const).pow 2).mul
          ((hh.sub continuous_const).pow 2))
        (hBoundCo a b hfbound hhbound)
    exact ⟨hEqLim, hTend, hNonneg a b, hNonneg a b, hNonneg a b,
      hNonneg a b⟩
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ a b : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 2 * (h y - b) ^ 2) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => (f y - a) ^ 2 * (h y - b) ^ 2)) ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 * (h y - b) ^ 2))) := by
    intro β _ _ _ g hg f h hf hfbound hh hhbound a b
    obtain ⟨hEqLim, -, hTend, -⟩ :=
      hβ48 g hg (fun y => (f y - a) ^ 2 * (h y - b) ^ 2)
        (((hf.sub continuous_const).pow 2).mul
          ((hh.sub continuous_const).pow 2))
        (hBoundCo a b hfbound hhbound)
    exact ⟨hEqLim, hTend, hNonneg a b⟩
  exact ⟨hα, hβ⟩
