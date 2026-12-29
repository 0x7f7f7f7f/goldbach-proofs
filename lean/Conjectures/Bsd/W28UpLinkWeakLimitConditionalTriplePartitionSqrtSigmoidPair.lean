import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

open MeasureTheory
theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionSqrtSigmoidPair : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - a) / √(1 + (f y - a) ^ 2))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - a) / √(1 + (f y - a) ^ 2))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) / √(1 + (f y - a) ^ 2)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) / √(1 + (f y - a) ^ 2))) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 1 / √(1 + (f y - a) ^ 2)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => 1 / √(1 + (f y - a) ^ 2)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => 1 / √(1 + (f y - a) ^ 2))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => 1 / √(1 + (f y - a) ^ 2))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => 1 / √(1 + (f y - a) ^ 2)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => 1 / √(1 + (f y - a) ^ 2))) ∧ -1 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) ≤ 1 ∧ 0 ≤ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 1 / √(1 + (f y - a) ^ 2)) ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => 1 / √(1 + (f y - a) ^ 2)) ≤ 1 ∧ MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => ((f y - a) / √(1 + (f y - a) ^ 2)) ^ 2 + (1 / √(1 + (f y - a) ^ 2)) ^ 2) = 1)) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ a : ℝ, MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - a) / √(1 + (f y - a) ^ 2))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - a) / √(1 + (f y - a) ^ 2))) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 1 / √(1 + (f y - a) ^ 2)) = (((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => 1 / √(1 + (f y - a) ^ 2)) + (((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => 1 / √(1 + (f y - a) ^ 2))) + (((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal) * MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => 1 / √(1 + (f y - a) ^ 2))) ∧ -1 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) / √(1 + (f y - a) ^ 2)) ≤ 1 ∧ 0 ≤ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 1 / √(1 + (f y - a) ^ 2)) ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => 1 / √(1 + (f y - a) ^ 2)) ≤ 1 ∧ MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => ((f y - a) / √(1 + (f y - a) ^ 2)) ^ 2 + (1 / √(1 + (f y - a) ^ 2)) ^ 2) = 1)))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 t r q dt dr dq ht hr hq mt mr mq
  have core := (Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
    data l m L M L2 M2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 t t r q (Set.Subset.refl t) dt dr dq ht ht hr hq mt mr mq).2.2
  have nz : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 :=
    fun h => mt (measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) h)
  let μ := ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)
  have : IsProbabilityMeasure μ := ⟨(Conjectures.Bsd.W28UpLinkWeakLimitConditional
    data l m L M L2 M2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ ((ht.union hr).union hq) nz).2.2.1⟩
  have prob {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
      (ν : Measure β) [IsProbabilityMeasure ν] (u : β → ℝ) (hu : Continuous u)
      (b : ∀ y, |u y| ≤ 1) : -1 ≤ ∫ y, u y ∂ν ∧ (∫ y, u y ∂ν) ≤ 1 := by
    have z : Integrable u ν := Integrable.of_bound hu.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact b y)
    constructor
    · simpa using integral_mono (integrable_const (-1:ℝ)) z (fun y => (abs_le.mp (b y)).1)
    · simpa using integral_mono z (integrable_const (1:ℝ)) (fun y => (abs_le.mp (b y)).2)
  have zz (x : ℝ) : (x/√(1+x^2))^2 + (1/√(1+x^2))^2 = 1 := by
    rw [div_pow,div_pow,Real.sq_sqrt (by positivity),← add_div,one_pow,add_comm,div_self (by positivity)]
  have test {β : Type} [TopologicalSpace β] (f : β → ℝ) (hf : Continuous f) (a : ℝ) :
      let u := fun y => (f y-a)/√(1+(f y-a)^2)
      let v := fun y => 1/√(1+(f y-a)^2)
      Continuous u ∧ (∃ c, ∀ y, |u y| ≤ c) ∧ (∀ y, |u y| ≤ 1) ∧
      Continuous v ∧ (∃ c, ∀ y, |v y| ≤ c) ∧ (∀ y, |v y| ≤ 1) ∧ (∀ y, 0 ≤ v y) := by
    intro u v
    have cf := hf.sub (continuous_const (y:=a))
    have d := ((continuous_const (y:=(1:ℝ))).add (cf.pow 2)).sqrt
    have t (y) : √(1+(f y-a)^2) ≠ 0 := by positivity
    have p (y) : 0 ≤ v y := by unfold v;positivity
    have l (y) : (u y)^2 + (v y)^2 = 1 := zz _
    have b (y) : |u y| ≤ 1 := by rw [abs_le];constructor <;> nlinarith [l y,sq_nonneg (v y)]
    have c (y) : |v y| ≤ 1 := by rw [abs_of_nonneg (p y)];nlinarith [l y,sq_nonneg (u y)]
    exact ⟨cf.div d t,⟨1,b⟩,b,continuous_const.div d t,⟨1,c⟩,c,p⟩
  constructor
  · intro f hf _ a
    obtain ⟨cf,bf,j,cg,bg,k,p⟩ := test f hf a
    have h := core.1 _ cf bf
    have z := core.1 _ cg bg
    have y := prob μ _ cf j
    have v := prob μ _ cg k
    exact ⟨h.1,h.2.2.1,z.1,z.2.2.1,y.1,y.2,integral_nonneg p,v.2,by simp only [zz];change (∫ _ : α, (1:ℝ) ∂μ) = 1;simp⟩
  · intro β _ _ _ g hg f hf _ a
    have : IsProbabilityMeasure (μ.map g) :=
      ⟨by rw [Measure.map_apply hg.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    obtain ⟨cf,bf,j,cg,bg,k,p⟩ := test f hf a
    have y := prob (μ.map g) _ cf j
    have v := prob (μ.map g) _ cg k
    exact ⟨(core.2 g hg _ cf bf).1,(core.2 g hg _ cg bg).1,y.1,y.2,integral_nonneg p,v.2,
      by simp only [zz];change (∫ _ : β, (1:ℝ) ∂(μ.map g)) = 1;simp⟩
