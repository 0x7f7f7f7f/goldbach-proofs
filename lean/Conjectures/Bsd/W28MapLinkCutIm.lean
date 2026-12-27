import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine

theorem Conjectures.Bsd.W28MapLinkCutIm : (∀ {C D : Conjectures.Bsd.SeedC03.Sheet} {F : C.Map D} [F.PP] (l m : F.Link) {f : C.Arr}, f.On l.src m.src → m.cut f.im = m.iso.map (F.arr f).im) := by
  intro C D F _ l m f h
  have d : F.Dom f.src := by rw [h.src]; exact l.dom
  have e : F.Dom f.tgt := by rw [h.tgt]; exact m.dom
  have u : f.im ≤ m.src.full := by rw [← h.tgt]; exact f.im_le_full
  have p := Conjectures.Bsd.SeedC03.Sheet.Map.PP.map (F := F) f f.src.full d e le_rfl
  rw [Conjectures.Bsd.SeedC03.Sheet.Map.PP.full (F := F) f.src d, ← F.src_arr f] at p
  change m.iso.map (Conjectures.Bsd.SeedC03.Sheet.Map.PP.cut (F := F) (f.im ⊓ m.src.full)) = _
  rw [inf_eq_left.mpr u]
  exact congrArg m.iso.map p
