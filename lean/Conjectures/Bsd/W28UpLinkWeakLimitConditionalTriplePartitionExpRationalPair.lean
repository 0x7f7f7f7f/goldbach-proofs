import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

open MeasureTheory
set_option maxHeartbeats 400000 in
theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionExpRationalPair : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1))) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 2 / ((f y - a).exp + 1)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => 2 / ((f y - a).exp + 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => 2 / ((f y - a).exp + 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => 2 / ((f y - a).exp + 1))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => 2 / ((f y - a).exp + 1)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => 2 / ((f y - a).exp + 1))) ∧ -1 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) ≤ 1 ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 2 / ((f y - a).exp + 1)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 2 / ((f y - a).exp + 1)) ≤ 2 ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1) + 2 / ((f y - a).exp + 1)) = 1)) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1))) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 2 / ((f y - a).exp + 1)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => 2 / ((f y - a).exp + 1)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => 2 / ((f y - a).exp + 1))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => 2 / ((f y - a).exp + 1))) ∧ -1 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1)) ≤ 1 ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 2 / ((f y - a).exp + 1)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 2 / ((f y - a).exp + 1)) ≤ 2 ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => ((f y - a).exp - 1) / ((f y - a).exp + 1) + 2 / ((f y - a).exp + 1)) = 1)))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 t r q dt dr dq ht hr hq mt mr mq
  have core := (Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
    data l m L M L2 M2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 t t r q (Set.Subset.refl t) dt dr dq ht ht hr hq mt mr mq).2.2
  have nz : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 :=
    fun h => mt (measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) h)
  let μ := ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)
  haveI : IsProbabilityMeasure μ := ⟨(Conjectures.Bsd.W28UpLinkWeakLimitConditional
    data l m L M L2 M2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ((ht.union hr).union hq) nz).2.2.1⟩
  have test {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
      (ν : Measure β) [IsProbabilityMeasure ν] (f : β → ℝ) (hf : Continuous f) (a : ℝ) :
      let u := fun y => (Real.exp (f y - a) - 1) / (Real.exp (f y - a) + 1)
      let v := fun y => 2 / (Real.exp (f y - a) + 1)
      Continuous u ∧ (∃ c, ∀ y, |u y| ≤ c) ∧ Continuous v ∧ (∃ c, ∀ y, |v y| ≤ c) ∧
      -1 ≤ ∫ y, u y ∂ν ∧ (∫ y, u y ∂ν) ≤ 1 ∧ 0 ≤ ∫ y, v y ∂ν ∧ (∫ y, v y ∂ν) ≤ 2 ∧
      (∫ y, u y + v y ∂ν) = 1 := by
    intro u v
    have ce : Continuous (fun y => Real.exp (f y - a)) :=
      Real.continuous_exp.comp (hf.sub continuous_const)
    have den : ∀ y, Real.exp (f y - a) + 1 ≠ 0 := fun y => by positivity
    have hu : Continuous u := (ce.sub continuous_const).div (ce.add continuous_const) den
    have hv : Continuous v := continuous_const.div (ce.add continuous_const) den
    have e (y) : u y + v y = 1 := by
      unfold u v
      rw [← add_div,div_eq_iff (by positivity)]
      ring
    have p (y) : 0 ≤ v y := by unfold v; positivity
    have bv (y) : |v y| ≤ 2 := by
      rw [abs_of_nonneg (p y)]
      unfold v
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.exp_pos (f y - a)]
    have bu (y) : |u y| ≤ 1 := by
      have hh := (abs_le.mp (bv y)).2
      exact abs_le.mpr ⟨by linarith [e y],by linarith [e y,p y]⟩
    have iu : Integrable u ν := Integrable.of_bound hu.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact bu y)
    have iv : Integrable v ν := Integrable.of_bound hv.aestronglyMeasurable 2
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact bv y)
    refine ⟨hu,⟨1,bu⟩,hv,⟨2,bv⟩,?_,?_,integral_nonneg p,?_,?_⟩
    · simpa using integral_mono (integrable_const (-1:ℝ)) iu (fun y => (abs_le.mp (bu y)).1)
    · simpa using integral_mono iu (integrable_const (1:ℝ)) (fun y => (abs_le.mp (bu y)).2)
    · simpa using integral_mono iv (integrable_const (2:ℝ)) (fun y => (abs_le.mp (bv y)).2)
    · simp only [e]
      simp
  constructor
  · intro f hf _ a
    obtain ⟨cf,bf,cg,bg,h⟩ := test μ f hf a
    have p := core.1 _ cf bf
    have z := core.1 _ cg bg
    exact ⟨p.1,p.2.2.1,z.1,z.2.2.1,h⟩
  · intro β _ _ _ g hg f hf _ a
    haveI : IsProbabilityMeasure (μ.map g) :=
      ⟨by rw [Measure.map_apply hg.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    obtain ⟨cf,bf,cg,bg,h⟩ := test (μ.map g) f hf a
    exact ⟨(core.2 g hg _ cf bf).1,(core.2 g hg _ cg bg).1,h⟩

