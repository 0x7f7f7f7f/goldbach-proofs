import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpDataCutIm
import Conjectures.Bsd.W28MapLinkCutIm
import Conjectures.Bsd.W28ArrIsoInvComp

open Conjectures.Bsd.SeedC03

theorem Conjectures.Bsd.W28UpLinkHim : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] (l m : F.Link) {f : ∀ i, (C i).Arr}, Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U f → (data.arr f).On l.src m.src → m.cut (data.cut (fun i => (f i).im)) = (m.iso.comp ((F.arr (data.arr f)).comp l.iso.inv)).im) := by
  intro ι U C _ E D _ data F _ l m f hf hOn
  have hinv : l.iso.inv.Epi := (Conjectures.Bsd.W28ArrIsoInvComp l.isIso).2.2
  have htgt : l.iso.inv.tgt = (F.arr (data.arr f)).src := by
    rw [Sheet.Arr.tgt_inv, F.src_arr, hOn.src]
    exact l.iso_on.src
  rw [Conjectures.Bsd.W28UpDataCutIm data hf,
    Conjectures.Bsd.W28MapLinkCutIm l m hOn,
    Sheet.Arr.im_comp, Sheet.Arr.Epi.im_comp hinv htgt]
