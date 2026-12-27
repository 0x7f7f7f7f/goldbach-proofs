import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine

theorem Conjectures.Bsd.W28UpDataCutIm : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] {D : Conjectures.Bsd.SeedC03.Sheet} [D.Length] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C D) {f : ∀ i, (C i).Arr}, Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U f → data.cut (fun i => (f i).im) = (data.arr f).im) := by
  intro ι U C _ D _ data f hf
  change data.cut (fun i => (f i).map (f i).src.full) = (data.arr f).map (data.arr f).src.full
  rw [data.cut_map hf (.full hf.src), data.cut_full hf.src, data.src_arr]
