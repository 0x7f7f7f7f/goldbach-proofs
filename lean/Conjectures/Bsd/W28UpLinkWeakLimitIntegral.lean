import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkHim
import Conjectures.Bsd.W28UpLinkLawReal
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitIntegral : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ i, MeasureTheory.IsFiniteMeasure (L i).law) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law) M.law ∧ (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law s → m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im) ∧ ∀ φ : MeasureTheory.SimpleFunc α ℝ, Filter.Tendsto (fun i => MeasureTheory.integral (L i).law (fun x => φ x)) (U : Filter ι) (nhds (MeasureTheory.integral M.law (fun x => φ x)))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ X Y L M hf hOn hcomp hrr hrrM
  have hfin : ∀ {R : Type 1} [Ring R] [MetricSpace R]
      (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
      MeasureTheory.IsFiniteMeasure K.law := by
    intro R _ _ K
    refine ⟨?_⟩
    rw [K.law_apply MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have htriple : ∀ s : Set α, MeasurableSet s →
      m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im ∧
      Filter.Tendsto (fun i => ((L i).law).real s) (U : Filter ι)
        (nhds (M.law.real s)) ∧
      Filter.Tendsto (fun i => (L i).law s) (U : Filter ι)
        (nhds (M.law s)) := by
    intro s hs
    have hrealT := Conjectures.Bsd.W28UpLinkLawReal data l m L M hs
      (hf s hs) (hOn s hs) (hcomp s hs) (hrr s hs) (hrrM s hs)
    refine ⟨?_, hrealT, ?_⟩
    · have him := Conjectures.Bsd.W28UpLinkHim data l m (hf s hs) (hOn s hs)
      rw [hcomp s hs] at him
      exact him
    · have henn : ∀ {R : Type 1} [Ring R] [MetricSpace R]
          (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
          K.law s = ENNReal.ofReal (K.law.real s) := by
        intro R _ _ K
        have hreal : K.law.real s =
            Conjectures.Bsd.RadcomMegaC07C08.rr (K.event s) := by
          rw [MeasureTheory.Measure.real, K.law_apply hs,
            ENNReal.toReal_ofReal
              (Conjectures.Bsd.RadcomMegaC07C08.rr_nonneg _)]
        rw [hreal, ← K.law_apply hs]
      have hfun : (fun i => (L i).law s) =
          fun i => ENNReal.ofReal (((L i).law).real s) :=
        funext fun i => henn (L i)
      rw [hfun, henn M]
      exact (ENNReal.continuous_ofReal.tendsto _).comp hrealT
  refine ⟨fun i => hfin (L i),
    ⟨hfin M, fun hs => (htriple _ hs.measurableSet).2.2⟩,
    fun s hs => (htriple s hs.measurableSet).1, ?_⟩
  intro φ
  have hInt : ∀ {R : Type 1} [Ring R] [MetricSpace R]
      (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
      MeasureTheory.integral K.law (fun x => φ x) =
        ∑ x ∈ φ.range, K.law.real (φ ⁻¹' {x}) • x := by
    intro R _ _ K
    haveI := hfin K
    exact MeasureTheory.SimpleFunc.integral_eq_sum φ
      (MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure φ)
  simp_rw [hInt]
  have hterm : ∀ x : ℝ, Filter.Tendsto
      (fun i => ((L i).law).real (φ ⁻¹' {x}) • x) (U : Filter ι)
      (nhds (M.law.real (φ ⁻¹' {x}) • x)) := by
    intro x
    have hsx : MeasurableSet (φ ⁻¹' {x}) :=
      φ.measurable (measurableSet_singleton x)
    have hrealT := (htriple (φ ⁻¹' {x}) hsx).2.1
    simpa [smul_eq_mul] using hrealT.mul_const x
  induction φ.range using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x t hx ih =>
      simp only [Finset.sum_insert hx]
      exact (hterm x).add ih
