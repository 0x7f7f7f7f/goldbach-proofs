import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionLorentzPair : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 + (f y - a) ^ 2)⁻¹) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (1 + (f y - a) ^ 2)⁻¹) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (1 + (f y - a) ^ 2)⁻¹)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (1 + (f y - a) ^ 2)⁻¹)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (1 + (f y - a) ^ 2)⁻¹) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (1 + (f y - a) ^ 2)⁻¹)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 + (f y - a) ^ 2)⁻¹) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 + (f y - a) ^ 2)⁻¹) ≤ 1 ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) ≤ 1 ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 + (f y - a) ^ 2)⁻¹ + (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) = 1)) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 + (f y - a) ^ 2)⁻¹) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (1 + (f y - a) ^ 2)⁻¹) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (1 + (f y - a) ^ 2)⁻¹)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (1 + (f y - a) ^ 2)⁻¹)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹)) ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 + (f y - a) ^ 2)⁻¹) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 + (f y - a) ^ 2)⁻¹) ≤ 1 ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) ≤ 1 ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 + (f y - a) ^ 2)⁻¹ + (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) = 1))))) := by
  intro ι U C _inst1 _inst2 E D _inst3 _inst4 _inst5 data F _inst6 _inst7 l m α _inst8 _inst9 _inst10 _inst11 X Y L M X2 Y2 L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t r q hd1 hd2 hd3 hct hcr hcq hmt hmr hmq
  have hdenpos : ∀ (u : ℝ), 0 < 1 + u ^ 2 := by
    intro u
    have h := sq_nonneg u
    linarith
  have hphicont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => (1 + (f y - a) ^ 2)⁻¹) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf a
    exact (continuous_const.add ((hf.sub continuous_const).pow 2)).inv₀ (fun y => ne_of_gt (hdenpos (f y - a)))
  have hthetacont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf a
    exact ((hf.sub continuous_const).pow 2).mul (hphicont f hf a)
  have hphibounds : ∀ (u : ℝ), 0 ≤ (1 + u ^ 2)⁻¹ ∧ (1 + u ^ 2)⁻¹ ≤ 1 := by
    intro u
    refine ⟨inv_nonneg.mpr (le_of_lt (hdenpos u)), ?_⟩
    apply inv_le_one_of_one_le₀
    have h := sq_nonneg u
    linarith
  have hthetabounds : ∀ (u : ℝ), 0 ≤ u ^ 2 * (1 + u ^ 2)⁻¹ ∧ u ^ 2 * (1 + u ^ 2)⁻¹ ≤ 1 := by
    intro u
    refine ⟨mul_nonneg (sq_nonneg u) (hphibounds u).1, ?_⟩
    have hle : u ^ 2 ≤ 1 + u ^ 2 := by linarith
    have h := div_le_one_of_le₀ hle (le_of_lt (hdenpos u))
    rwa [div_eq_mul_inv] at h
  have hphibound : ∀ {γ : Type} (f : γ → ℝ) (a : ℝ), ∃ C' : ℝ, ∀ y, |(1 + (f y - a) ^ 2)⁻¹| ≤ C' := by
    intro γ f a
    refine ⟨1, fun y => ?_⟩
    rw [abs_of_nonneg (hphibounds (f y - a)).1]
    exact (hphibounds (f y - a)).2
  have hthetabound : ∀ {γ : Type} (f : γ → ℝ) (a : ℝ), ∃ C' : ℝ, ∀ y, |(f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹| ≤ C' := by
    intro γ f a
    refine ⟨1, fun y => ?_⟩
    rw [abs_of_nonneg (hthetabounds (f y - a)).1]
    exact (hthetabounds (f y - a)).2
  have hnested := Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t t r q (Set.Subset.refl t) hd1 hd2 hd3 hct hct hcr hcq hmt hmr hmq
  have hcore := hnested.2.2
  have hcu : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r ∪ q) := (hct.union hcr).union hcq
  have hmu : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 := by
    intro hzero
    exact hmt (MeasureTheory.measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) hzero)
  have hcond := Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (t ∪ r ∪ q) hcu hmu
  have hmass : (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) Set.univ = 1 := hcond.2.2.1
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) := ⟨hmass⟩
  have hIntBounds : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (μ : MeasureTheory.Measure γ) [MeasureTheory.IsProbabilityMeasure μ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, 0 ≤ MeasureTheory.integral μ (fun y => (1 + (f y - a) ^ 2)⁻¹) ∧ MeasureTheory.integral μ (fun y => (1 + (f y - a) ^ 2)⁻¹) ≤ 1 ∧ 0 ≤ MeasureTheory.integral μ (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) ∧ MeasureTheory.integral μ (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) ≤ 1 ∧ MeasureTheory.integral μ (fun y => (1 + (f y - a) ^ 2)⁻¹ + (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) = 1 := by
    intro γ _instγ1 _instγ2 _instγ3 μ _instμ f hf a
    have hintphi : MeasureTheory.Integrable (fun y => (1 + (f y - a) ^ 2)⁻¹) μ :=
      MeasureTheory.Integrable.of_bound (hphicont f hf a).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hphibounds (f y - a)).1]; exact (hphibounds (f y - a)).2))
    have hinttheta : MeasureTheory.Integrable (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) μ :=
      MeasureTheory.Integrable.of_bound (hthetacont f hf a).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hthetabounds (f y - a)).1]; exact (hthetabounds (f y - a)).2))
    have hphinonneg : 0 ≤ MeasureTheory.integral μ (fun y => (1 + (f y - a) ^ 2)⁻¹) :=
      MeasureTheory.integral_nonneg_of_ae (MeasureTheory.ae_of_all μ (fun y => (hphibounds (f y - a)).1))
    have hthetanonneg : 0 ≤ MeasureTheory.integral μ (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) :=
      MeasureTheory.integral_nonneg_of_ae (MeasureTheory.ae_of_all μ (fun y => (hthetabounds (f y - a)).1))
    have hphile : MeasureTheory.integral μ (fun y => (1 + (f y - a) ^ 2)⁻¹) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hintphi (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => (hphibounds (f y - a)).2))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hthetale : MeasureTheory.integral μ (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hinttheta (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => (hthetabounds (f y - a)).2))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hsum : MeasureTheory.integral μ (fun y => (1 + (f y - a) ^ 2)⁻¹ + (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) = 1 := by
      have h := MeasureTheory.integral_congr_ae (μ := μ) (f := fun y => (1 + (f y - a) ^ 2)⁻¹ + (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) (g := fun _ => (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => by
        have hne : (1 : ℝ) + (f y - a) ^ 2 ≠ 0 := ne_of_gt (hdenpos (f y - a))
        have heq : (1 + (f y - a) ^ 2)⁻¹ + (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹ = (1 + (f y - a) ^ 2) * (1 + (f y - a) ^ 2)⁻¹ := by ring
        show (1 + (f y - a) ^ 2)⁻¹ + (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹ = 1
        rw [heq]
        exact mul_inv_cancel₀ hne))
      rw [h, MeasureTheory.integral_const]
      simp
    exact ⟨hphinonneg, hphile, hthetanonneg, hthetale, hsum⟩
  refine ⟨?_, ?_⟩
  · intro f hf _hfb a
    have hdecompphi := hcore.1 (fun y => (1 + (f y - a) ^ 2)⁻¹) (hphicont f hf a) (hphibound f a)
    have hdecomptheta := hcore.1 (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) (hthetacont f hf a) (hthetabound f a)
    have hb := hIntBounds (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f hf a
    exact ⟨hdecompphi.1, hdecompphi.2.2.1, hdecomptheta.1, hdecomptheta.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  · intro β _instβ1 _instβ2 _instβ3 g hg f hf _hfb a
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) :=
      ⟨by rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ, Set.preimage_univ, hmass]⟩
    have hdecompphi := hcore.2 g hg (fun y => (1 + (f y - a) ^ 2)⁻¹) (hphicont f hf a) (hphibound f a)
    have hdecomptheta := hcore.2 g hg (fun y => (f y - a) ^ 2 * (1 + (f y - a) ^ 2)⁻¹) (hthetacont f hf a) (hthetabound f a)
    have hb := hIntBounds ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f hf a
    exact ⟨hdecompphi.1, hdecomptheta.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
