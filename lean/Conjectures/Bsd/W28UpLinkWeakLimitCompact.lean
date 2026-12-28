import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkLawReal
import Conjectures.Bsd.W28UpLinkWeakLimitBounded
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitCompact : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ i, MeasureTheory.IsFiniteMeasure (L i).law) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law) M.law ∧ (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law s → m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im) ∧ (∀ f : α → ℝ, Continuous f → HasCompactSupport f → Filter.Tendsto (fun i => MeasureTheory.integral (L i).law f) (U : Filter ι) (nhds (MeasureTheory.integral M.law f))) ∧ ∀ K : Set α, IsCompact K → ∀ f : α → ℝ, Continuous f → Filter.Tendsto (fun i => MeasureTheory.integral ((L i).law.restrict K) f) (U : Filter ι) (nhds (MeasureTheory.integral (M.law.restrict K) f))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M hf hOn hcomp hrr hrrM
  classical
  obtain ⟨hfinL, hweak, hhim, -, hbounded⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitBounded data l m L M hf hOn hcomp hrr hrrM
  refine ⟨hfinL, hweak, hhim, ?_, ?_⟩
  · intro f hfcont hsupp
    obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn hfcont.continuousOn
    refine hbounded f hfcont.measurable ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · calc |f x| = ‖f x‖ := (Real.norm_eq_abs (f x)).symm
        _ ≤ C := hC x hx
        _ ≤ max C 0 := le_max_left C 0
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (subset_tsupport f (Function.mem_support.mpr hne))
      rw [hfx]
      simp [le_max_right C 0]
  · intro K hK f hfcont
    have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfcont.continuousOn
    have hbound : ∃ C' : ℝ, ∀ x : α, |K.indicator f x| ≤ C' := by
      refine ⟨max C 0, fun x => ?_⟩
      rw [Set.indicator_apply]
      split_ifs with hx
      · calc |f x| = ‖f x‖ := (Real.norm_eq_abs (f x)).symm
          _ ≤ C := hC x hx
          _ ≤ max C 0 := le_max_left C 0
      · simp [le_max_right C 0]
    have hconv := hbounded (K.indicator f)
      (hfcont.measurable.indicator hKmeas) hbound
    have hfun : (fun i => MeasureTheory.integral ((L i).law.restrict K) f) =
        fun i => MeasureTheory.integral (L i).law (K.indicator f) := by
      funext i
      exact (MeasureTheory.integral_indicator hKmeas).symm
    rw [hfun, ← MeasureTheory.integral_indicator hKmeas]
    exact hconv
