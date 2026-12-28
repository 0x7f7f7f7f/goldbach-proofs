import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionExpMoment : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ θ a b c d : ℝ,MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.exp (θ * (f y - a))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => Real.exp (θ * (f y - b)))) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => Real.exp (θ * (f y - c))))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => Real.exp (θ * (f y - d)))) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ∀ a b c d : ℝ,MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) (fun y => Real.exp (θ * (f y - a))) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) (fun y => Real.exp (θ * (f y - b)))) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) (fun y => Real.exp (θ * (f y - c))))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) (fun y => Real.exp (θ * (f y - d))))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => Real.exp (θ * (f y - a))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => Real.exp (θ * (f y - a)))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ θ a b c d : ℝ,MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.exp (θ * (f y - a))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => Real.exp (θ * (f y - b)))) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => Real.exp (θ * (f y - c))))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => Real.exp (θ * (f y - d)))) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ∀ a b c d : ℝ,MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.exp (θ * (f y - a))) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral (((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t).map g) (fun y => Real.exp (θ * (f y - b)))) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral (((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r).map g) (fun y => Real.exp (θ * (f y - c))))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral (((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q).map g) (fun y => Real.exp (θ * (f y - d))))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => Real.exp (θ * (f y - a))) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => Real.exp (θ * (f y - a)))))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  have hBoundExp : ∀ {γ : Type} {f : γ → ℝ} {θ a : ℝ},
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |Real.exp (θ * (f x - a))| ≤ C := by
    intro γ f θ a hbound
    obtain ⟨Cf, hCf⟩ := hbound
    refine ⟨Real.exp (|θ| * (max Cf 0 + |a|)), fun x => ?_⟩
    have h1 : |f x| ≤ max Cf 0 := le_trans (hCf x) (le_max_left Cf 0)
    have h2 : |f x - a| ≤ max Cf 0 + |a| :=
      le_trans (abs_sub (f x) a) (by linarith [h1])
    rw [Real.abs_exp]
    refine Real.exp_le_exp.mpr ?_
    calc θ * (f x - a) ≤ |θ * (f x - a)| := le_abs_self _
      _ = |θ| * |f x - a| := abs_mul θ (f x - a)
      _ ≤ |θ| * (max Cf 0 + |a|) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg θ)
  have hShift : ∀ {γ : Type} [MeasurableSpace γ]
      {μ : MeasureTheory.Measure γ} {f : γ → ℝ} {θ a b : ℝ},
      MeasureTheory.integral μ (fun y => Real.exp (θ * (f y - a))) =
        Real.exp (θ * (b - a)) *
          MeasureTheory.integral μ (fun y => Real.exp (θ * (f y - b))) := by
    intro γ _ μ f θ a b
    rw [← MeasureTheory.integral_const_mul]
    refine congrArg (MeasureTheory.integral μ) (funext fun y => ?_)
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  have hIdent : ∀ {γ : Type} [MeasurableSpace γ]
      {μU μT μR μQ : MeasureTheory.Measure γ}
      {wT wR wQ θ a b c d : ℝ} {f : γ → ℝ},
      MeasureTheory.integral μU (fun y => Real.exp (θ * (f y - a))) =
        (wT * MeasureTheory.integral μT (fun y => Real.exp (θ * (f y - a))) +
          wR * MeasureTheory.integral μR (fun y => Real.exp (θ * (f y - a)))) +
          wQ * MeasureTheory.integral μQ (fun y => Real.exp (θ * (f y - a))) →
      MeasureTheory.integral μU (fun y => Real.exp (θ * (f y - a))) =
        (wT * (Real.exp (θ * (b - a)) *
            MeasureTheory.integral μT (fun y => Real.exp (θ * (f y - b)))) +
          wR * (Real.exp (θ * (c - a)) *
            MeasureTheory.integral μR (fun y => Real.exp (θ * (f y - c))))) +
          wQ * (Real.exp (θ * (d - a)) *
            MeasureTheory.integral μQ (fun y => Real.exp (θ * (f y - d)))) := by
    intro γ _ μU μT μR μQ wT wR wQ θ a b c d f h
    rw [h, hShift (μ := μT) (b := b), hShift (μ := μR) (b := c),
      hShift (μ := μQ) (b := d)]
  intro t r q hdtr hdtq hdrq ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, hα48, hβ48⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t t r q le_rfl hdtr hdtq hdrq ht ht hr hq ht0 hr0 hq0
  have hα : (∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ θ a b c d : ℝ,MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.exp (θ * (f y - a))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => Real.exp (θ * (f y - b)))) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => Real.exp (θ * (f y - c))))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => Real.exp (θ * (f y - d)))) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ∀ a b c d : ℝ,MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) (fun y => Real.exp (θ * (f y - a))) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) (fun y => Real.exp (θ * (f y - b)))) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) (fun y => Real.exp (θ * (f y - c))))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) (fun y => Real.exp (θ * (f y - d))))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => Real.exp (θ * (f y - a))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => Real.exp (θ * (f y - a)))))) := by
    intro f hf hbound θ a b c d
    obtain ⟨hEqLim, hEqEach, hTend, -⟩ :=
      hα48 (fun y => Real.exp (θ * (f y - a)))
        (Real.continuous_exp.comp
          (continuous_const.mul (hf.sub continuous_const)))
        (hBoundExp hbound)
    refine ⟨hIdent hEqLim, ?_, hTend⟩
    intro i hit hir hiq a b c d
    obtain ⟨-, hEqEach2, -, -⟩ :=
      hα48 (fun y => Real.exp (θ * (f y - a)))
        (Real.continuous_exp.comp
          (continuous_const.mul (hf.sub continuous_const)))
        (hBoundExp hbound)
    exact hIdent (hEqEach2 i hit hir hiq)
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ θ a b c d : ℝ,MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.exp (θ * (f y - a))) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => Real.exp (θ * (f y - b)))) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => Real.exp (θ * (f y - c))))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => Real.exp (θ * (f y - d)))) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ∀ a b c d : ℝ,MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.exp (θ * (f y - a))) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (b - a)) * MeasureTheory.integral (((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t).map g) (fun y => Real.exp (θ * (f y - b)))) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (c - a)) * MeasureTheory.integral (((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r).map g) (fun y => Real.exp (θ * (f y - c))))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (Real.exp (θ * (d - a)) * MeasureTheory.integral (((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q).map g) (fun y => Real.exp (θ * (f y - d))))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral (((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)).map g) fun y => Real.exp (θ * (f y - a))) U (nhds (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) fun y => Real.exp (θ * (f y - a)))))) := by
    intro β _ _ _ g hg f hf hbound θ a b c d
    obtain ⟨hEqLim, hEqEach, hTend, -⟩ :=
      hβ48 g hg (fun y => Real.exp (θ * (f y - a)))
        (Real.continuous_exp.comp
          (continuous_const.mul (hf.sub continuous_const)))
        (hBoundExp hbound)
    refine ⟨hIdent hEqLim, ?_, hTend⟩
    intro i hit hir hiq a b c d
    obtain ⟨-, hEqEach2, -, -⟩ :=
      hβ48 g hg (fun y => Real.exp (θ * (f y - a)))
        (Real.continuous_exp.comp
          (continuous_const.mul (hf.sub continuous_const)))
        (hBoundExp hbound)
    exact hIdent (hEqEach2 i hit hir hiq)
  exact ⟨hα, hβ⟩
