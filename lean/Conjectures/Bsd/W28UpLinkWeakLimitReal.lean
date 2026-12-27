import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkLen
import Conjectures.Bsd.W28UpLinkHim

theorem Conjectures.Bsd.W28UpLinkWeakLimitReal : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → ∀ s : Set α, MeasurableSet s → m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im ∧ Filter.Tendsto (fun i => ((L i).law).real s) (U : Filter ι) (nhds (M.law.real s))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ X Y L M hf hOn hcomp hrr hrrM s hs
  refine ⟨?_, ?_⟩
  · have him := Conjectures.Bsd.W28UpLinkHim data l m (hf s hs) (hOn s hs)
    rw [hcomp s hs] at him
    exact him
  · have hreal : ∀ {R : Type 1} [Ring R] [MetricSpace R]
        (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
        K.law.real s = Conjectures.Bsd.RadcomMegaC07C08.rr (K.event s) := by
      intro R _ _ K
      rw [MeasureTheory.Measure.real, K.law_apply hs,
        ENNReal.toReal_ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr_nonneg _)]
    have ht := Conjectures.Bsd.W28UpLinkLen data l m (hf s hs) (hOn s hs)
    rw [hcomp s hs] at ht
    have hfun : (fun i => ((L i).law).real s) =
        fun i => Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s) :=
      funext fun i => (hreal (L i)).trans (hrr s hs i)
    rw [hfun, (hreal M).trans (hrrM s hs)]
    exact ht
