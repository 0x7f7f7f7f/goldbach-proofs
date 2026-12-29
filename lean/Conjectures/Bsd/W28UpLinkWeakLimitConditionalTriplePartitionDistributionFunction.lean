import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

open MeasureTheory Filter Topology ProbabilityTheory

private theorem w28MassSplit {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (t r q : Set α) (d : Disjoint t r) (e : Disjoint t q)
    (h : Disjoint r q) (hr : MeasurableSet r) (hq : MeasurableSet q)
    (nt : μ t ≠ 0) (nr : μ r ≠ 0) (nq : μ q ≠ 0) (s : Set α) :
    let P := fun a => (μ a)⁻¹ • μ.restrict a
    let w := fun a => (μ a * (μ (t ∪ r ∪ q))⁻¹).toReal
    (P (t ∪ r ∪ q) s).toReal =
      w t * (P t s).toReal + w r * (P r s).toReal + w q * (P q s).toReal := by
  intro P w
  have cancel (a : Set α) (na : μ a ≠ 0) :
      w a * (P a s).toReal = ((μ (t ∪ r ∪ q))⁻¹).toReal * (μ.restrict a s).toReal := by
    unfold w P
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hn := (ENNReal.toReal_pos na (measure_ne_top μ a)).ne'
    rw [mul_comm (μ a).toReal, mul_assoc, ← mul_assoc (μ a).toReal,
      mul_inv_cancel₀ hn, one_mul]
  rw [cancel t nt, cancel r nr, cancel q nq]
  have du : Disjoint (t ∪ r) q := disjoint_sup_left.mpr ⟨e,h⟩
  unfold P
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, Measure.restrict_union du hq,
    Measure.restrict_union d hr, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), mul_add, mul_add]

private theorem w28Cdf {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) (hf : Measurable f) :
    let F := fun x => (μ {y | f y ≤ x}).toReal
    Monotone F ∧ Tendsto (fun n : ℕ => F (n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => F (-(n:ℝ))) atTop (𝓝 0) ∧
    (∀ x : ℝ, ∀ u : ℕ → ℝ, Antitone u → (∀ n, x ≤ u n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => F (u n)) atTop (𝓝 (F x))) := by
  intro F
  haveI : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have he : F = ⇑(cdf (μ.map f)) := by
    funext x
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hf measurableSet_Iic]
    rfl
  rw [he]
  refine ⟨monotone_cdf _, (tendsto_cdf_atTop _).comp tendsto_natCast_atTop_atTop,
    (tendsto_cdf_atBot _).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop), ?_⟩
  intro x u _ hu lim
  have ht : Tendsto u atTop (𝓝[Set.Ici x] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall hu⟩
  exact ((cdf (μ.map f)).right_continuous x).tendsto.comp ht

set_option maxHeartbeats 400000 in
theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalTriplePartitionDistributionFunction : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → ((∀ f : α → ℝ, Continuous f → ((∀ x : ℝ, (fun x => ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) {y | f y ≤ x}).toReal) x = ((((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * (fun x => ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) {y | f y ≤ x}).toReal) x + ((((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * (fun x => ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) {y | f y ≤ x}).toReal) x) + ((((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * (fun x => ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) {y | f y ≤ x}).toReal) x)) ∧ (Monotone (fun x => ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) {y | f y ≤ x}).toReal) ∧ Filter.Tendsto (fun n : ℕ => (fun x => ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) {y | f y ≤ x}).toReal) (n : ℝ)) Filter.atTop (nhds 1) ∧ Filter.Tendsto (fun n : ℕ => (fun x => ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) {y | f y ≤ x}).toReal) (-(n : ℝ))) Filter.atTop (nhds 0) ∧ (∀ x : ℝ, ∀ u : ℕ → ℝ, Antitone u → (∀ n, x ≤ u n) → Filter.Tendsto u Filter.atTop (nhds x) → Filter.Tendsto (fun n => (fun x => ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) {y | f y ≤ x}).toReal) (u n)) Filter.atTop (nhds ((fun x => ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) {y | f y ≤ x}).toReal) x)))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f : β → ℝ, Continuous f → ((∀ x : ℝ, (fun x => (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) {y | f y ≤ x}).toReal) x = ((((((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * (fun x => (((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) {y | f y ≤ x}).toReal) x + ((((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * (fun x => (((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) {y | f y ≤ x}).toReal) x) + ((((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal)) * (fun x => (((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) {y | f y ≤ x}).toReal) x)) ∧ (Monotone (fun x => (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) {y | f y ≤ x}).toReal) ∧ Filter.Tendsto (fun n : ℕ => (fun x => (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) {y | f y ≤ x}).toReal) (n : ℝ)) Filter.atTop (nhds 1) ∧ Filter.Tendsto (fun n : ℕ => (fun x => (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) {y | f y ≤ x}).toReal) (-(n : ℝ))) Filter.atTop (nhds 0) ∧ (∀ x : ℝ, ∀ u : ℕ → ℝ, Antitone u → (∀ n, x ≤ u n) → Filter.Tendsto u Filter.atTop (nhds x) → Filter.Tendsto (fun n => (fun x => (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) {y | f y ≤ x}).toReal) (u n)) Filter.atTop (nhds ((fun x => (((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) {y | f y ≤ x}).toReal) x)))))))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 t r q d e h ht hr hq mt mr mq
  haveI : IsFiniteMeasure (M.law + M2.law) :=
    (Conjectures.Bsd.W28UpLinkWeakLimitMixture
      data l m L M L2 M2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).2.1.finite
  have nz : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 :=
    fun hh => mt (measure_mono_null (Set.subset_union_left.trans Set.subset_union_left) hh)
  let μ := ((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)
  haveI : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel nz (measure_ne_top _ _)]
  have parts := w28MassSplit (M.law + M2.law) t r q d e h hr.measurableSet hq.measurableSet mt mr mq
  constructor
  · intro f hf
    exact ⟨fun x => parts {y | f y ≤ x}, w28Cdf μ f hf.measurable⟩
  · intro β _ _ _ g hg f hf
    haveI : IsProbabilityMeasure (μ.map g) :=
      ⟨by rw [Measure.map_apply hg.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ⟨?_, w28Cdf (μ.map g) f hf.measurable⟩
    intro x
    have hs : MeasurableSet {y | f y ≤ x} := measurableSet_le hf.measurable measurable_const
    simp only [Measure.map_apply hg.measurable hs]
    exact parts (g ⁻¹' {y | f y ≤ x})

