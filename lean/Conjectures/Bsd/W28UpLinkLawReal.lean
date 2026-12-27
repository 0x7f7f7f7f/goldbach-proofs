import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkLen
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkLen

theorem Conjectures.Bsd.W28UpLinkLawReal : ((∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {s : Set α}, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s) → (data.arr (fun i => (L i).proj s)).On l.src m.src → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s → (∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s) → Filter.Tendsto (fun i => ((L i).law).real s) (U : Filter ι) (nhds (M.law.real s)))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ X Y L M s hs hf ho he hr ht
  have h := Conjectures.Bsd.W28UpLinkLen data l m hf ho
  rw [he] at h
  have hL (i : ι) : (L i).law.real s = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s) := by
    rw [MeasureTheory.measureReal_def, (L i).law_apply hs, ENNReal.toReal_ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr_nonneg _), hr i]
  rw [MeasureTheory.measureReal_def, M.law_apply hs, ENNReal.toReal_ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr_nonneg _), ht]
  simpa only [hL] using h
