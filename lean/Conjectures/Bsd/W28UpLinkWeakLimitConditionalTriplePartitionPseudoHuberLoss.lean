import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionPseudoHuberLoss : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) = ((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1))) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) = ((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  have hLossNonneg : ∀ {γ : Type} {f : γ → ℝ} (δ a : ℝ) (y : γ),
      0 ≤ δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1) := by
    intro γ f δ a y
    have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + ((f y - a) / δ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((f y - a) / δ)])
    rw [Real.sqrt_one] at h1
    exact mul_nonneg (by positivity) (by linarith [h1])
  have hBound : ∀ {γ : Type} {f : γ → ℝ} (δ : ℝ), 0 < δ → ∀ a : ℝ,
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |δ ^ 2 * (Real.sqrt (1 + ((f x - a) / δ) ^ 2) - 1)| ≤ C := by
    intro γ f δ hδ a hbound
    obtain ⟨Cf, hCf⟩ := hbound
    refine ⟨δ * (max Cf 0 + |a|), fun x => ?_⟩
    have h1 : |f x| ≤ max Cf 0 := le_trans (hCf x) (le_max_left Cf 0)
    have hle : |f x - a| ≤ max Cf 0 + |a| :=
      le_trans (abs_sub (f x) a) (by linarith [h1])
    have hsqrt : Real.sqrt (1 + ((f x - a) / δ) ^ 2) ≤ 1 + |(f x - a) / δ| := by
      have h := Real.sqrt_le_sqrt
        (show 1 + ((f x - a) / δ) ^ 2 ≤ (1 + |(f x - a) / δ|) ^ 2 by
          nlinarith [sq_abs ((f x - a) / δ), abs_nonneg ((f x - a) / δ)])
      rwa [Real.sqrt_sq (by positivity)] at h
    have hloss : δ ^ 2 * (Real.sqrt (1 + ((f x - a) / δ) ^ 2) - 1) ≤ δ * |f x - a| := by
      have h2 : δ ^ 2 * (Real.sqrt (1 + ((f x - a) / δ) ^ 2) - 1) ≤
          δ ^ 2 * |(f x - a) / δ| :=
        mul_le_mul_of_nonneg_left (by linarith [hsqrt]) (by positivity)
      have h3 : δ ^ 2 * |(f x - a) / δ| = δ * |f x - a| := by
        rw [abs_div, abs_of_pos hδ]
        field_simp
      rwa [h3] at h2
    rw [abs_of_nonneg (hLossNonneg δ a x)]
    exact le_trans hloss (mul_le_mul_of_nonneg_left hle (le_of_lt hδ))
  have hCont : ∀ {γ : Type} [TopologicalSpace γ] {f : γ → ℝ},
      Continuous f → ∀ δ a : ℝ,
      Continuous (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) := by
    intro γ _ f hf δ a
    exact continuous_const.mul
      ((Real.continuous_sqrt.comp
        (continuous_const.add (((hf.sub continuous_const).div_const δ).pow 2))).sub
        continuous_const)
  have hNonneg : ∀ {γ : Type} [MeasurableSpace γ]
      {μ : MeasureTheory.Measure γ} {f : γ → ℝ} (δ a : ℝ),
      0 ≤ MeasureTheory.integral μ
        (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) := by
    intro γ _ μ f δ a
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun y => hLossNonneg δ a y))
  intro t r q hdtr hdtq hdrq ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hα48, hβ48⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t t r q le_rfl hdtr hdtq hdrq ht ht hr hq ht0 hr0 hq0
  have hα : (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) = ((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1))) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)))) := by
    intro f hf hfbound δ hδ a
    obtain ⟨hEqLim, -, hTend, -⟩ :=
      hα48 (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) (hCont hf δ a)
        (hBound δ hδ a hfbound)
    exact ⟨hEqLim, hTend, hNonneg δ a, hNonneg δ a, hNonneg δ a, hNonneg δ a⟩
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) = ((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)))) := by
    intro β _ _ _ g hg f hf hfbound δ hδ a
    obtain ⟨hEqLim, -, -, -⟩ :=
      hβ48 g hg (fun y => δ ^ 2 * (Real.sqrt (1 + ((f y - a) / δ) ^ 2) - 1)) (hCont hf δ a)
        (hBound δ hδ a hfbound)
    exact ⟨hEqLim, hNonneg δ a⟩
  exact ⟨hα, hβ⟩
