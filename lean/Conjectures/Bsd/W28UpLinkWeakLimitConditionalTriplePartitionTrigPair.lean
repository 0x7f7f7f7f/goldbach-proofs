import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionTrigPair : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ k a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.cos (k * (f y - a))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => Real.cos (k * (f y - a))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => Real.cos (k * (f y - a)))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => Real.cos (k * (f y - a)))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => Real.cos (k * (f y - a))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => Real.cos (k * (f y - a)))) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.sin (k * (f y - a))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => Real.sin (k * (f y - a))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => Real.sin (k * (f y - a)))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => Real.sin (k * (f y - a)))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => Real.sin (k * (f y - a))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => Real.sin (k * (f y - a)))) ∧ |MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.cos (k * (f y - a)))| ≤ 1 ∧ |MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.sin (k * (f y - a)))| ≤ 1 ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.cos (k * (f y - a)) ^ 2 + Real.sin (k * (f y - a)) ^ 2) = 1)) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ k a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.cos (k * (f y - a))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => Real.cos (k * (f y - a))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => Real.cos (k * (f y - a)))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => Real.cos (k * (f y - a)))) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.sin (k * (f y - a))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => Real.sin (k * (f y - a))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => Real.sin (k * (f y - a)))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => Real.sin (k * (f y - a)))) ∧ |MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.cos (k * (f y - a)))| ≤ 1 ∧ |MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.sin (k * (f y - a)))| ≤ 1 ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.cos (k * (f y - a)) ^ 2 + Real.sin (k * (f y - a)) ^ 2) = 1))))) := by
  intro ι U C _inst1 _inst2 E D _inst3 _inst4 _inst5 data F _inst6 _inst7 l m α _inst8 _inst9 _inst10 _inst11 X Y L M X2 Y2 L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t r q hd1 hd2 hd3 hct hcr hcq hmt hmr hmq
  have hcoscont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ k a : ℝ, Continuous (fun y => Real.cos (k * (f y - a))) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf k a
    exact Real.continuous_cos.comp (continuous_const.mul (hf.sub continuous_const))
  have hsincont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ k a : ℝ, Continuous (fun y => Real.sin (k * (f y - a))) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf k a
    exact Real.continuous_sin.comp (continuous_const.mul (hf.sub continuous_const))
  have hcosbound : ∀ {γ : Type} (f : γ → ℝ) (k a : ℝ), ∃ C' : ℝ, ∀ y, |Real.cos (k * (f y - a))| ≤ C' := by
    intro γ f k a
    refine ⟨1, fun y => ?_⟩
    rw [abs_le]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hsinbound : ∀ {γ : Type} (f : γ → ℝ) (k a : ℝ), ∃ C' : ℝ, ∀ y, |Real.sin (k * (f y - a))| ≤ C' := by
    intro γ f k a
    refine ⟨1, fun y => ?_⟩
    rw [abs_le]
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hnested := Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t t r q (Set.Subset.refl t) hd1 hd2 hd3 hct hct hcr hcq hmt hmr hmq
  have hcore := hnested.2.2
  have hcu : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r ∪ q) := (hct.union hcr).union hcq
  have hmu : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 := by
    intro hzero
    exact hmt (MeasureTheory.measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) hzero)
  have hcond := Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (t ∪ r ∪ q) hcu hmu
  have hmass : (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) Set.univ = 1 := hcond.2.2.1
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) := ⟨hmass⟩
  have hIntBounds : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (μ : MeasureTheory.Measure γ) [MeasureTheory.IsProbabilityMeasure μ] (f : γ → ℝ), Continuous f → ∀ k a : ℝ, |MeasureTheory.integral μ (fun y => Real.cos (k * (f y - a)))| ≤ 1 ∧ |MeasureTheory.integral μ (fun y => Real.sin (k * (f y - a)))| ≤ 1 ∧ MeasureTheory.integral μ (fun y => Real.cos (k * (f y - a)) ^ 2 + Real.sin (k * (f y - a)) ^ 2) = 1 := by
    intro γ _instγ1 _instγ2 _instγ3 μ _instμ f hf k a
    have hintcosabs : MeasureTheory.Integrable (fun y => |Real.cos (k * (f y - a))|) μ :=
      MeasureTheory.Integrable.of_bound ((hcoscont f hf k a).abs).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
    have hintsinabs : MeasureTheory.Integrable (fun y => |Real.sin (k * (f y - a))|) μ :=
      MeasureTheory.Integrable.of_bound ((hsincont f hf k a).abs).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩))
    have hcosle : MeasureTheory.integral μ (fun y => |Real.cos (k * (f y - a))|) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hintcosabs (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hsinle : MeasureTheory.integral μ (fun y => |Real.sin (k * (f y - a))|) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hintsinabs (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hcosabs : |MeasureTheory.integral μ (fun y => Real.cos (k * (f y - a)))| ≤ 1 :=
      le_trans (MeasureTheory.abs_integral_le_integral_abs) hcosle
    have hsinabs : |MeasureTheory.integral μ (fun y => Real.sin (k * (f y - a)))| ≤ 1 :=
      le_trans (MeasureTheory.abs_integral_le_integral_abs) hsinle
    have hsq : MeasureTheory.integral μ (fun y => Real.cos (k * (f y - a)) ^ 2 + Real.sin (k * (f y - a)) ^ 2) = 1 := by
      have h := MeasureTheory.integral_congr_ae (μ := μ) (f := fun y => Real.cos (k * (f y - a)) ^ 2 + Real.sin (k * (f y - a)) ^ 2) (g := fun _ => (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => by have hcs := Real.cos_sq' (k * (f y - a)); linarith))
      rw [h, MeasureTheory.integral_const]
      simp
    exact ⟨hcosabs, hsinabs, hsq⟩
  refine ⟨?_, ?_⟩
  · intro f hf _hfb k a
    have hdecompcos := hcore.1 (fun y => Real.cos (k * (f y - a))) (hcoscont f hf k a) (hcosbound f k a)
    have hdecompsin := hcore.1 (fun y => Real.sin (k * (f y - a))) (hsincont f hf k a) (hsinbound f k a)
    have hb := hIntBounds (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f hf k a
    exact ⟨hdecompcos.1, hdecompcos.2.2.1, hdecompsin.1, hdecompsin.2.2.1, hb.1, hb.2.1, hb.2.2⟩
  · intro β _instβ1 _instβ2 _instβ3 g hg f hf _hfb k a
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) :=
      ⟨by rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ, Set.preimage_univ, hmass]⟩
    have hdecompcos := hcore.2 g hg (fun y => Real.cos (k * (f y - a))) (hcoscont f hf k a) (hcosbound f k a)
    have hdecompsin := hcore.2 g hg (fun y => Real.sin (k * (f y - a))) (hsincont f hf k a) (hsinbound f k a)
    have hb := hIntBounds ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f hf k a
    exact ⟨hdecompcos.1, hdecompsin.1, hb.1, hb.2.1, hb.2.2⟩
