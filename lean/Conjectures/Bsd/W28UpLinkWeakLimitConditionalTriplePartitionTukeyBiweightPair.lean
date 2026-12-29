import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionTukeyBiweightPair : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => 1 - (1 - min 1 ((f y - a)^2))^3) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => 1 - (1 - min 1 ((f y - a)^2))^3)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 - min 1 ((f y - a)^2))^3) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (1 - min 1 ((f y - a)^2))^3) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (1 - min 1 ((f y - a)^2))^3)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (1 - min 1 ((f y - a)^2))^3)) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (1 - min 1 ((f y - a)^2))^3) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (1 - min 1 ((f y - a)^2))^3)) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) ≤ 1 ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 - min 1 ((f y - a)^2))^3) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 - min 1 ((f y - a)^2))^3) ≤ 1 ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (1 - (1 - min 1 ((f y - a)^2))^3) + (1 - min 1 ((f y - a)^2))^3) = 1)) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 - min 1 ((f y - a)^2))^3) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (1 - min 1 ((f y - a)^2))^3) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (1 - min 1 ((f y - a)^2))^3)) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (1 - min 1 ((f y - a)^2))^3)) ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) ≤ 1 ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 - min 1 ((f y - a)^2))^3) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 - min 1 ((f y - a)^2))^3) ≤ 1 ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (1 - (1 - min 1 ((f y - a)^2))^3) + (1 - min 1 ((f y - a)^2))^3) = 1))))) := by
  intro ι U C _inst1 _inst2 E D _inst3 _inst4 _inst5 data F _inst6 _inst7 l m α _inst8 _inst9 _inst10 _inst11 X Y L M X2 Y2 L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t r q hd1 hd2 hd3 hct hcr hcq hmt hmr hmq
  have hpt : ∀ (u : ℝ), 0 ≤ 1 - (1 - min 1 (u^2))^3 ∧ 1 - (1 - min 1 (u^2))^3 ≤ 1 ∧ 0 ≤ (1 - min 1 (u^2))^3 ∧ (1 - min 1 (u^2))^3 ≤ 1 := by
    intro u
    have hv : 0 ≤ min 1 (u^2) ∧ min 1 (u^2) ≤ 1 :=
      ⟨le_min (by norm_num) (sq_nonneg u), min_le_left 1 (u^2)⟩
    have hw : 0 ≤ 1 - min 1 (u^2) ∧ 1 - min 1 (u^2) ≤ 1 :=
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have htheta : 0 ≤ (1 - min 1 (u^2))^3 ∧ (1 - min 1 (u^2))^3 ≤ 1 :=
      ⟨pow_nonneg hw.1 3, by calc (1 - min 1 (u^2))^3 ≤ (1 : ℝ)^3 := pow_le_pow_left₀ hw.1 hw.2 3
        _ = 1 := by norm_num⟩
    exact ⟨by linarith [htheta.2], by linarith [htheta.1], htheta.1, htheta.2⟩
  have hthetacont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => (1 - min 1 ((f y - a)^2))^3) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf a
    exact (continuous_const.sub (continuous_const.min ((hf.sub continuous_const).pow 2))).pow 3
  have hphicont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf a
    exact continuous_const.sub (hthetacont f hf a)
  have hphibound : ∀ {γ : Type} (f : γ → ℝ) (a : ℝ), ∃ C' : ℝ, ∀ y, |(1 - (1 - min 1 ((f y - a)^2))^3)| ≤ C' :=
    fun f a => ⟨1, fun y => by rw [abs_of_nonneg (hpt (f y - a)).1]; exact (hpt (f y - a)).2.1⟩
  have hthetabound : ∀ {γ : Type} (f : γ → ℝ) (a : ℝ), ∃ C' : ℝ, ∀ y, |((1 - min 1 ((f y - a)^2))^3)| ≤ C' :=
    fun f a => ⟨1, fun y => by rw [abs_of_nonneg (hpt (f y - a)).2.2.1]; exact (hpt (f y - a)).2.2.2⟩
  have hnested := Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t t r q (Set.Subset.refl t) hd1 hd2 hd3 hct hct hcr hcq hmt hmr hmq
  have hcore := hnested.2.2
  have hcu : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r ∪ q) := (hct.union hcr).union hcq
  have hmu : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 := by
    intro hzero
    exact hmt (MeasureTheory.measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) hzero)
  have hcond := Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (t ∪ r ∪ q) hcu hmu
  have hmass : (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) Set.univ = 1 := hcond.2.2.1
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) := ⟨hmass⟩
  have hIntBounds : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (μ : MeasureTheory.Measure γ) [MeasureTheory.IsProbabilityMeasure μ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, 0 ≤ MeasureTheory.integral μ (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) ∧ MeasureTheory.integral μ (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) ≤ 1 ∧ 0 ≤ MeasureTheory.integral μ (fun y => (1 - min 1 ((f y - a)^2))^3) ∧ MeasureTheory.integral μ (fun y => (1 - min 1 ((f y - a)^2))^3) ≤ 1 ∧ MeasureTheory.integral μ (fun y => 1 - (1 - min 1 ((f y - a)^2))^3 + ((1 - min 1 ((f y - a)^2))^3)) = 1 := by
    intro γ _instγ1 _instγ2 _instγ3 μ _instμ f hf a
    have hintphi : MeasureTheory.Integrable (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) μ :=
      MeasureTheory.Integrable.of_bound (hphicont f hf a).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hpt (f y - a)).1]; exact (hpt (f y - a)).2.1))
    have hinttheta : MeasureTheory.Integrable (fun y => (1 - min 1 ((f y - a)^2))^3) μ :=
      MeasureTheory.Integrable.of_bound (hthetacont f hf a).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hpt (f y - a)).2.2.1]; exact (hpt (f y - a)).2.2.2))
    have hphige : 0 ≤ MeasureTheory.integral μ (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) := by
      have h := MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const (0 : ℝ)) hintphi (MeasureTheory.ae_of_all μ (fun y => (hpt (f y - a)).1))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hphile : MeasureTheory.integral μ (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hintphi (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => (hpt (f y - a)).2.1))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hthetage : 0 ≤ MeasureTheory.integral μ (fun y => (1 - min 1 ((f y - a)^2))^3) := by
      have h := MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const (0 : ℝ)) hinttheta (MeasureTheory.ae_of_all μ (fun y => (hpt (f y - a)).2.2.1))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hthetale : MeasureTheory.integral μ (fun y => (1 - min 1 ((f y - a)^2))^3) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hinttheta (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => (hpt (f y - a)).2.2.2))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hsum : MeasureTheory.integral μ (fun y => 1 - (1 - min 1 ((f y - a)^2))^3 + ((1 - min 1 ((f y - a)^2))^3)) = 1 := by
      have h := MeasureTheory.integral_congr_ae (μ := μ) (f := fun y => 1 - (1 - min 1 ((f y - a)^2))^3 + ((1 - min 1 ((f y - a)^2))^3)) (g := fun _ => (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => by ring))
      rw [h, MeasureTheory.integral_const]
      simp
    exact ⟨hphige, hphile, hthetage, hthetale, hsum⟩
  refine ⟨?_, ?_⟩
  · intro f hf _hfb a
    have hdecompphi := hcore.1 (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) (hphicont f hf a) (hphibound f a)
    have hdecomptheta := hcore.1 (fun y => (1 - min 1 ((f y - a)^2))^3) (hthetacont f hf a) (hthetabound f a)
    have hb := hIntBounds (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f hf a
    exact ⟨hdecompphi.1, hdecompphi.2.2.1, hdecomptheta.1, hdecomptheta.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  · intro β _instβ1 _instβ2 _instβ3 g hg f hf _hfb a
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) :=
      ⟨by rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ, Set.preimage_univ, hmass]⟩
    have hdecompphi := hcore.2 g hg (fun y => 1 - (1 - min 1 ((f y - a)^2))^3) (hphicont f hf a) (hphibound f a)
    have hdecomptheta := hcore.2 g hg (fun y => (1 - min 1 ((f y - a)^2))^3) (hthetacont f hf a) (hthetabound f a)
    have hb := hIntBounds ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f hf a
    exact ⟨hdecompphi.1, hdecomptheta.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
