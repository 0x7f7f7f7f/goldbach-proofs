import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkLawReal
import Conjectures.Bsd.W28UpLinkWeakLimitBounded
import Conjectures.Bsd.W28UpLinkWeakLimitContinuous
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitComplex : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ i, MeasureTheory.IsFiniteMeasure (L i).law) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law) M.law ∧ (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law s → m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im) ∧ (∀ f : α → ℂ, Continuous f → (∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral (L i).law f) (U : Filter ι) (nhds (MeasureTheory.integral M.law f))) ∧ (∀ f : α → ℂ, Continuous f → HasCompactSupport f → Filter.Tendsto (fun i => MeasureTheory.integral (L i).law f) (U : Filter ι) (nhds (MeasureTheory.integral M.law f))) ∧ ∀ K : Set α, IsCompact K → ∀ f : α → ℂ, Continuous f → Filter.Tendsto (fun i => MeasureTheory.integral ((L i).law.restrict K) f) (U : Filter ι) (nhds (MeasureTheory.integral (M.law.restrict K) f))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M hf hOn hcomp hrr hrrM
  classical
  obtain ⟨hfinL, hweak, hhim, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitContinuous data l m L M hf hOn hcomp hrr hrrM
  obtain ⟨-, -, -, -, hbounded⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitBounded data l m L M hf hOn hcomp hrr hrrM
  have hfinM : MeasureTheory.IsFiniteMeasure M.law := by
    refine ⟨?_⟩
    rw [M.law_apply MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have hcomplex : ∀ f : α → ℂ, Measurable f →
      (∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C) →
      Filter.Tendsto (fun i => MeasureTheory.integral (L i).law f)
        (U : Filter ι) (nhds (MeasureTheory.integral M.law f)) := by
    intro f hfmeas hbound
    obtain ⟨C, hC⟩ := hbound
    have hC' : ∀ x : α, ‖f x‖ ≤ max C 0 :=
      fun x => le_trans (hC x) (le_max_left C 0)
    have hre : Filter.Tendsto
        (fun i => MeasureTheory.integral (L i).law (fun x => (f x).re))
        (U : Filter ι)
        (nhds (MeasureTheory.integral M.law (fun x => (f x).re))) :=
      hbounded (fun x => (f x).re) (Complex.measurable_re.comp hfmeas)
        ⟨max C 0, fun x => le_trans (Complex.abs_re_le_norm (f x)) (hC' x)⟩
    have him : Filter.Tendsto
        (fun i => MeasureTheory.integral (L i).law (fun x => (f x).im))
        (U : Filter ι)
        (nhds (MeasureTheory.integral M.law (fun x => (f x).im))) :=
      hbounded (fun x => (f x).im) (Complex.measurable_im.comp hfmeas)
        ⟨max C 0, fun x => le_trans (Complex.abs_im_le_norm (f x)) (hC' x)⟩
    have hInt : ∀ i, MeasureTheory.Integrable f (L i).law := by
      intro i
      haveI := hfinL i
      exact MeasureTheory.Integrable.of_bound hfmeas.aestronglyMeasurable
        (max C 0) (Filter.Eventually.of_forall hC')
    have hIntM : MeasureTheory.Integrable f M.law := by
      haveI := hfinM
      exact MeasureTheory.Integrable.of_bound hfmeas.aestronglyMeasurable
        (max C 0) (Filter.Eventually.of_forall hC')
    have heq : ∀ i, MeasureTheory.integral (L i).law f =
        ((MeasureTheory.integral (L i).law (fun x => (f x).re) : ℝ) : ℂ) +
          ((MeasureTheory.integral (L i).law (fun x => (f x).im) : ℝ) : ℂ) * Complex.I := by
      intro i
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
          zero_mul, add_zero]
        exact (integral_re (hInt i)).symm
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
          zero_mul, add_zero, zero_add]
        exact (integral_im (hInt i)).symm
    have heqM : MeasureTheory.integral M.law f =
        ((MeasureTheory.integral M.law (fun x => (f x).re) : ℝ) : ℂ) +
          ((MeasureTheory.integral M.law (fun x => (f x).im) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
          zero_mul, add_zero]
        exact (integral_re hIntM).symm
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
          zero_mul, add_zero, zero_add]
        exact (integral_im hIntM).symm
    rw [funext heq, heqM]
    have hreC : Filter.Tendsto
        (fun i => ((MeasureTheory.integral (L i).law (fun x => (f x).re) : ℝ) : ℂ))
        (U : Filter ι)
        (nhds ((MeasureTheory.integral M.law (fun x => (f x).re) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hre
    have himC : Filter.Tendsto
        (fun i => ((MeasureTheory.integral (L i).law (fun x => (f x).im) : ℝ) : ℂ))
        (U : Filter ι)
        (nhds ((MeasureTheory.integral M.law (fun x => (f x).im) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp him
    exact hreC.add (himC.mul_const Complex.I)
  refine ⟨hfinL, hweak, hhim, ?_, ?_, ?_⟩
  · intro f hfcont hbound
    exact hcomplex f hfcont.measurable hbound
  · intro f hfcont hsupp
    obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn hfcont.continuousOn
    refine hcomplex f hfcont.measurable ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact le_trans (hC x hx) (le_max_left C 0)
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (subset_tsupport f (Function.mem_support.mpr hne))
      rw [hfx]
      simp [le_max_right C 0]
  · intro K hK f hfcont
    have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfcont.continuousOn
    have hbound : ∃ C' : ℝ, ∀ x : α, ‖K.indicator f x‖ ≤ C' := by
      refine ⟨max C 0, fun x => ?_⟩
      rw [Set.indicator_apply]
      split_ifs with hx
      · exact le_trans (hC x hx) (le_max_left C 0)
      · simp [le_max_right C 0]
    have hconv := hcomplex (K.indicator f)
      (hfcont.measurable.indicator hKmeas) hbound
    have hfun : (fun i => MeasureTheory.integral ((L i).law.restrict K) f) =
        fun i => MeasureTheory.integral (L i).law (K.indicator f) := by
      funext i
      exact (MeasureTheory.integral_indicator hKmeas).symm
    rw [hfun, ← MeasureTheory.integral_indicator hKmeas]
    exact hconv
