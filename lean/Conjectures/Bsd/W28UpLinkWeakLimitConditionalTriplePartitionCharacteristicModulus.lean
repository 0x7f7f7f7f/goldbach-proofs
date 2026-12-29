import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionCharacteristicModulus : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.cos (f y - a)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => Real.cos (f y - a)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => Real.cos (f y - a))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => Real.cos (f y - a))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => Real.cos (f y - a)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => Real.cos (f y - a))) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.sin (f y - a)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => Real.sin (f y - a)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => Real.sin (f y - a))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => Real.sin (f y - a))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => Real.sin (f y - a)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => Real.sin (f y - a))) ∧ -1 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.cos (f y - a)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.cos (f y - a)) ≤ 1 ∧ -1 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.sin (f y - a)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.sin (f y - a)) ≤ 1 ∧ (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.cos (f y - a)) ^ 2 + MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => Real.sin (f y - a)) ^ 2 ≤ 1))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.cos (f y - a)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => Real.cos (f y - a)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => Real.cos (f y - a))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => Real.cos (f y - a))) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.sin (f y - a)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => Real.sin (f y - a)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => Real.sin (f y - a))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => Real.sin (f y - a))) ∧ -1 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.cos (f y - a)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.cos (f y - a)) ≤ 1 ∧ -1 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.sin (f y - a)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.sin (f y - a)) ≤ 1 ∧ (MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.cos (f y - a)) ^ 2 + MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => Real.sin (f y - a)) ^ 2 ≤ 1)))))) := by
  intro ι U C _inst1 _inst2 E D _inst3 _inst4 _inst5 data F _inst6 _inst7 l m α _inst8 _inst9 _inst10 _inst11 X Y L M X2 Y2 L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t r q hd1 hd2 hd3 hct hcr hcq hmt hmr hmq
  have hcoscont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => Real.cos (f y - a)) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf a
    exact Real.continuous_cos.comp (hf.sub continuous_const)
  have hsincont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => Real.sin (f y - a)) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf a
    exact Real.continuous_sin.comp (hf.sub continuous_const)
  have hcosbound : ∀ {γ : Type} (f : γ → ℝ) (a : ℝ), ∃ C' : ℝ, ∀ y, |Real.cos (f y - a)| ≤ C' :=
    fun f a => ⟨1, fun y => Real.abs_cos_le_one (f y - a)⟩
  have hsinbound : ∀ {γ : Type} (f : γ → ℝ) (a : ℝ), ∃ C' : ℝ, ∀ y, |Real.sin (f y - a)| ≤ C' :=
    fun f a => ⟨1, fun y => Real.abs_sin_le_one (f y - a)⟩
  have hnested := Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t t r q (Set.Subset.refl t) hd1 hd2 hd3 hct hct hcr hcq hmt hmr hmq
  have hcore := hnested.2.2
  have hcu : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r ∪ q) := (hct.union hcr).union hcq
  have hmu : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 := by
    intro hzero
    exact hmt (MeasureTheory.measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) hzero)
  have hcond := Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (t ∪ r ∪ q) hcu hmu
  have hmass : (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) Set.univ = 1 := hcond.2.2.1
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) := ⟨hmass⟩
  have hIntBounds : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (μ : MeasureTheory.Measure γ) [MeasureTheory.IsProbabilityMeasure μ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, -1 ≤ MeasureTheory.integral μ (fun y => Real.cos (f y - a)) ∧ MeasureTheory.integral μ (fun y => Real.cos (f y - a)) ≤ 1 ∧ -1 ≤ MeasureTheory.integral μ (fun y => Real.sin (f y - a)) ∧ MeasureTheory.integral μ (fun y => Real.sin (f y - a)) ≤ 1 ∧ (MeasureTheory.integral μ (fun y => Real.cos (f y - a))) ^ 2 + (MeasureTheory.integral μ (fun y => Real.sin (f y - a))) ^ 2 ≤ 1 := by
    intro γ _instγ1 _instγ2 _instγ3 μ _instμ f hf a
    have hintcos : MeasureTheory.Integrable (fun y => Real.cos (f y - a)) μ :=
      MeasureTheory.Integrable.of_bound (hcoscont f hf a).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one (f y - a)))
    have hintsin : MeasureTheory.Integrable (fun y => Real.sin (f y - a)) μ :=
      MeasureTheory.Integrable.of_bound (hsincont f hf a).aestronglyMeasurable 1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one (f y - a)))
    have hcosge : -1 ≤ MeasureTheory.integral μ (fun y => Real.cos (f y - a)) := by
      have h := MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const (-1 : ℝ)) hintcos (MeasureTheory.ae_of_all μ (fun y => Real.neg_one_le_cos (f y - a)))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hcosle : MeasureTheory.integral μ (fun y => Real.cos (f y - a)) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hintcos (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => Real.cos_le_one (f y - a)))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hsige : -1 ≤ MeasureTheory.integral μ (fun y => Real.sin (f y - a)) := by
      have h := MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const (-1 : ℝ)) hintsin (MeasureTheory.ae_of_all μ (fun y => Real.neg_one_le_sin (f y - a)))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    have hsile : MeasureTheory.integral μ (fun y => Real.sin (f y - a)) ≤ 1 := by
      have h := MeasureTheory.integral_mono_ae hintsin (MeasureTheory.integrable_const (1 : ℝ)) (MeasureTheory.ae_of_all μ (fun y => Real.sin_le_one (f y - a)))
      rw [MeasureTheory.integral_const] at h
      simpa using h
    set Cv := MeasureTheory.integral μ (fun y => Real.cos (f y - a)) with hCv
    set Sv := MeasureTheory.integral μ (fun y => Real.sin (f y - a)) with hSv
    have hcomb : Cv ^ 2 + Sv ^ 2 = MeasureTheory.integral μ (fun y => Cv * Real.cos (f y - a) + Sv * Real.sin (f y - a)) := by
      rw [MeasureTheory.integral_add (hintcos.const_mul Cv) (hintsin.const_mul Sv), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    have hpoint : ∀ y, Cv * Real.cos (f y - a) + Sv * Real.sin (f y - a) ≤ Real.sqrt (Cv ^ 2 + Sv ^ 2) := by
      intro y
      have hcs : Real.cos (f y - a) ^ 2 + Real.sin (f y - a) ^ 2 = 1 := by
        have hsin_sq := Real.sin_sq (f y - a)
        linarith
      have heq : (Cv * Real.cos (f y - a) + Sv * Real.sin (f y - a)) ^ 2 + (Cv * Real.sin (f y - a) - Sv * Real.cos (f y - a)) ^ 2 = Cv ^ 2 + Sv ^ 2 := by
        calc (Cv * Real.cos (f y - a) + Sv * Real.sin (f y - a)) ^ 2 + (Cv * Real.sin (f y - a) - Sv * Real.cos (f y - a)) ^ 2
            = (Cv ^ 2 + Sv ^ 2) * (Real.cos (f y - a) ^ 2 + Real.sin (f y - a) ^ 2) := by ring
          _ = Cv ^ 2 + Sv ^ 2 := by rw [hcs]; ring
      have hsq : (Cv * Real.cos (f y - a) + Sv * Real.sin (f y - a)) ^ 2 ≤ Cv ^ 2 + Sv ^ 2 := by
        have hnn := sq_nonneg (Cv * Real.sin (f y - a) - Sv * Real.cos (f y - a))
        linarith
      by_contra hgt
      push_neg at hgt
      have hsqrt_nn : 0 ≤ Real.sqrt (Cv ^ 2 + Sv ^ 2) := Real.sqrt_nonneg _
      have hsqrt_sq : (Real.sqrt (Cv ^ 2 + Sv ^ 2)) ^ 2 = Cv ^ 2 + Sv ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hpos : 0 < (Cv * Real.cos (f y - a) + Sv * Real.sin (f y - a) - Real.sqrt (Cv ^ 2 + Sv ^ 2)) * (Cv * Real.cos (f y - a) + Sv * Real.sin (f y - a) + Real.sqrt (Cv ^ 2 + Sv ^ 2)) :=
        mul_pos (sub_pos.mpr hgt) (by linarith)
      nlinarith [hpos, hsq, hsqrt_sq]
    have hle_sqrt : Cv ^ 2 + Sv ^ 2 ≤ Real.sqrt (Cv ^ 2 + Sv ^ 2) := by
      have h := MeasureTheory.integral_mono_ae ((hintcos.const_mul Cv).add (hintsin.const_mul Sv)) (MeasureTheory.integrable_const (Real.sqrt (Cv ^ 2 + Sv ^ 2))) (MeasureTheory.ae_of_all μ hpoint)
      rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at h
      nth_rewrite 1 [hcomb]
      simpa only [Pi.add_apply] using h
    have hmod : Cv ^ 2 + Sv ^ 2 ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      have hx_nn : (0 : ℝ) ≤ Cv ^ 2 + Sv ^ 2 := by positivity
      have hmul : (Cv ^ 2 + Sv ^ 2) * (Cv ^ 2 + Sv ^ 2) ≤ Real.sqrt (Cv ^ 2 + Sv ^ 2) * Real.sqrt (Cv ^ 2 + Sv ^ 2) :=
        mul_le_mul hle_sqrt hle_sqrt hx_nn (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hx_nn] at hmul
      nlinarith [hmul, hgt]
    exact ⟨hcosge, hcosle, hsige, hsile, hmod⟩
  refine ⟨?_, ?_⟩
  · intro f hf _hfb a
    have hdecompcos := hcore.1 (fun y => Real.cos (f y - a)) (hcoscont f hf a) (hcosbound f a)
    have hdecompsin := hcore.1 (fun y => Real.sin (f y - a)) (hsincont f hf a) (hsinbound f a)
    have hb := hIntBounds (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f hf a
    exact ⟨hdecompcos.1, hdecompcos.2.2.1, hdecompsin.1, hdecompsin.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  · intro β _instβ1 _instβ2 _instβ3 g hg f hf _hfb a
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) :=
      ⟨by rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ, Set.preimage_univ, hmass]⟩
    have hdecompcos := hcore.2 g hg (fun y => Real.cos (f y - a)) (hcoscont f hf a) (hcosbound f a)
    have hdecompsin := hcore.2 g hg (fun y => Real.sin (f y - a)) (hsincont f hf a) (hsinbound f a)
    have hb := hIntBounds ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f hf a
    exact ⟨hdecompcos.1, hdecompsin.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩

