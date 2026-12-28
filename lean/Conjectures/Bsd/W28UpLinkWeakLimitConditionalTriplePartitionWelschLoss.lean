import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionWelschLoss : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2))))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2))))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2))))) ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ≤ δ ^ 2 / 2 ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) ^ 2 / 2))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2))))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2))))) ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ≤ δ ^ 2 / 2 ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) ^ 2 / 2)))))) := by
  intro ι U C _inst1 _inst2 E D _inst3 _inst4 _inst5 data F _inst6 _inst7 l m α _inst8 _inst9 _inst10 _inst11 X Y L M X2 Y2 L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t r q hd1 hd2 hd3 hct hcr hcq hmt hmr hmq
  have hpoint : ∀ δ : ℝ, 0 < δ → ∀ u : ℝ, 0 ≤ δ ^ 2 / 2 * (1 - Real.exp (- ((u / δ) ^ 2))) ∧ δ ^ 2 / 2 * (1 - Real.exp (- ((u / δ) ^ 2))) ≤ δ ^ 2 / 2 ∧ δ ^ 2 / 2 * (1 - Real.exp (- ((u / δ) ^ 2))) ≤ u ^ 2 / 2 := by
    intro δ hδ u
    have ht : 0 ≤ (u / δ) ^ 2 := sq_nonneg _
    have hcoef : 0 ≤ δ ^ 2 / 2 := by positivity
    have hexppos : 0 < Real.exp (- ((u / δ) ^ 2)) := Real.exp_pos _
    have hexple : Real.exp (- ((u / δ) ^ 2)) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show - ((u / δ) ^ 2) ≤ 0 by linarith)
      simpa using h
    have hfacnn : 0 ≤ 1 - Real.exp (- ((u / δ) ^ 2)) := by linarith
    have hfacle : 1 - Real.exp (- ((u / δ) ^ 2)) ≤ 1 := by linarith
    have hnn : 0 ≤ δ ^ 2 / 2 * (1 - Real.exp (- ((u / δ) ^ 2))) := mul_nonneg hcoef hfacnn
    have hcap : δ ^ 2 / 2 * (1 - Real.exp (- ((u / δ) ^ 2))) ≤ δ ^ 2 / 2 := by
      have h := mul_le_mul_of_nonneg_left hfacle hcoef
      simpa using h
    have hlog : Real.log (Real.exp (- ((u / δ) ^ 2))) ≤ Real.exp (- ((u / δ) ^ 2)) - 1 :=
      Real.log_le_sub_one_of_pos hexppos
    rw [Real.log_exp] at hlog
    have hfacquad : 1 - Real.exp (- ((u / δ) ^ 2)) ≤ (u / δ) ^ 2 := by linarith
    have hquad : δ ^ 2 / 2 * (1 - Real.exp (- ((u / δ) ^ 2))) ≤ u ^ 2 / 2 := by
      have h := mul_le_mul_of_nonneg_left hfacquad hcoef
      have heq : δ ^ 2 / 2 * (u / δ) ^ 2 = u ^ 2 / 2 := by field_simp
      rwa [heq] at h
    exact ⟨hnn, hcap, hquad⟩
  have hcont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ δ a : ℝ, Continuous (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf δ a
    exact (continuous_one.sub (Real.continuous_exp.comp (((hf.sub continuous_const).div_const δ).pow 2).neg)).const_mul (δ ^ 2 / 2)
  have hquadcont : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (f : γ → ℝ), Continuous f → ∀ a : ℝ, Continuous (fun y => (f y - a) ^ 2 / 2) := by
    intro γ _instγ1 _instγ2 _instγ3 f hf a
    exact ((hf.sub continuous_const).pow 2).div_const 2
  have habs : ∀ {γ : Type} (f : γ → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → ∀ a : ℝ, ∀ z : γ, |f z - a| ≤ C + |a| := by
    intro γ f C hfC a z
    have h2 := abs_le.mp (hfC z)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self a]
  have hbound : ∀ {γ : Type} (f : γ → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → ∀ δ : ℝ, 0 < δ → ∀ a : ℝ, ∃ C' : ℝ, ∀ y, |δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))| ≤ C' := by
    intro γ f C hfC δ hδ a
    refine ⟨δ ^ 2 / 2, fun y => ?_⟩
    have hp := hpoint δ hδ (f y - a)
    rw [abs_of_nonneg hp.1]
    exact hp.2.1
  have hquadbound : ∀ {γ : Type} (f : γ → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → ∀ a : ℝ, ∃ C' : ℝ, ∀ y, |(f y - a) ^ 2 / 2| ≤ C' := by
    intro γ f C hfC a
    refine ⟨(C + |a|) ^ 2 / 2, fun y => ?_⟩
    have hsq : (f y - a) ^ 2 ≤ (C + |a|) ^ 2 := by
      rw [sq_le_sq]
      exact le_trans (habs f C hfC a y) (le_abs_self _)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hnested := Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t t r q (Set.Subset.refl t) hd1 hd2 hd3 hct hct hcr hcq hmt hmr hmq
  have hcore := hnested.2.2
  have hcu : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) (t ∪ r ∪ q) := (hct.union hcr).union hcq
  have hmu : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 := by
    intro hzero
    exact hmt (MeasureTheory.measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) hzero)
  have hcond := Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (t ∪ r ∪ q) hcu hmu
  have hmass : (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) Set.univ = 1 := hcond.2.2.1
  haveI : MeasureTheory.IsProbabilityMeasure (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) := ⟨hmass⟩
  have hIntBounds : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ] [BorelSpace γ] (μ : MeasureTheory.Measure γ) [MeasureTheory.IsProbabilityMeasure μ] (f : γ → ℝ), Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ δ : ℝ, 0 < δ → ∀ a : ℝ, 0 ≤ MeasureTheory.integral μ (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ∧ MeasureTheory.integral μ (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ≤ δ ^ 2 / 2 ∧ MeasureTheory.integral μ (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) ≤ MeasureTheory.integral μ (fun y => (f y - a) ^ 2 / 2) := by
    intro γ _instγ1 _instγ2 _instγ3 μ _instμ f hf hfb δ hδ a
    obtain ⟨C, hfC⟩ := hfb
    obtain ⟨C1, hC1⟩ := hbound f C hfC δ hδ a
    obtain ⟨C2, hC2⟩ := hquadbound f C hfC a
    have hintW : MeasureTheory.Integrable (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) μ :=
      MeasureTheory.Integrable.of_bound (hcont f hf δ a).aestronglyMeasurable C1 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs]; exact hC1 y))
    have hintQ : MeasureTheory.Integrable (fun y => (f y - a) ^ 2 / 2) μ :=
      MeasureTheory.Integrable.of_bound (hquadcont f hf a).aestronglyMeasurable C2 (MeasureTheory.ae_of_all μ (fun y => by rw [Real.norm_eq_abs]; exact hC2 y))
    have hnnint : 0 ≤ MeasureTheory.integral μ (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) :=
      MeasureTheory.integral_nonneg (fun y => (hpoint δ hδ (f y - a)).1)
    have hcap0 := MeasureTheory.integral_mono_ae hintW (MeasureTheory.integrable_const (δ ^ 2 / 2)) (MeasureTheory.ae_of_all μ (fun y => (hpoint δ hδ (f y - a)).2.1))
    rw [MeasureTheory.integral_const] at hcap0
    simp at hcap0
    have hquadint := MeasureTheory.integral_mono_ae hintW hintQ (MeasureTheory.ae_of_all μ (fun y => (hpoint δ hδ (f y - a)).2.2))
    exact ⟨hnnint, hcap0, hquadint⟩
  refine ⟨?_, ?_⟩
  · intro f hf hfb δ hδ a
    obtain ⟨C, hfC⟩ := hfb
    have hdecomp := hcore.1 (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) (hcont f hf δ a) (hbound f C hfC δ hδ a)
    have hb := hIntBounds (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f hf ⟨C, hfC⟩ δ hδ a
    exact ⟨hdecomp.1, hdecomp.2.2.1, hb.1, hb.2.1, hb.2.2⟩
  · intro β _instβ1 _instβ2 _instβ3 g hg f hf hfb δ hδ a
    obtain ⟨C, hfC⟩ := hfb
    haveI : MeasureTheory.IsProbabilityMeasure ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) :=
      ⟨by rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ, Set.preimage_univ, hmass]⟩
    have hdecomp := hcore.2 g hg (fun y => δ ^ 2 / 2 * (1 - Real.exp (- (((f y - a) / δ) ^ 2)))) (hcont f hf δ a) (hbound f C hfC δ hδ a)
    have hb := hIntBounds ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f hf ⟨C, hfC⟩ δ hδ a
    exact ⟨hdecomp.1, hb.1, hb.2.1, hb.2.2⟩
