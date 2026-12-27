import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkHim
import Conjectures.Bsd.W28MapLinkLenCut
import Conjectures.Bsd.W28UpDataCutIm

open Conjectures.Bsd.SeedC03

theorem Conjectures.Bsd.W28UpLinkLen : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {f : ∀ i, (C i).Arr}, Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U f → (data.arr f).On l.src m.src → Filter.Tendsto (fun i => Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (f i)) (U : Filter ι) (nhds (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (m.iso.comp ((F.arr (data.arr f)).comp l.iso.inv))))) := by
  intro ι U C _ E D _ _ data F _ _ l m f hf hOn
  have hfit : Sheet.UP.FitsCut U (fun i => (f i).im) :=
    Sheet.UP.FitsCut.mono (Sheet.UP.FitsCut.full hf.tgt)
      (Filter.Eventually.of_forall fun i => Sheet.Arr.im_le_full (f i))
  have hbound : data.cut (fun i => (f i).im) ≤ m.src.full := by
    rw [Conjectures.Bsd.W28UpDataCutIm data hf, ← hOn.tgt]
    exact Sheet.Arr.im_le_full _
  have hlen : HeckeWeil.AR.len (m.iso.comp ((F.arr (data.arr f)).comp l.iso.inv)) =
      HeckeWeil.AR.len (data.cut (fun i => (f i).im)) := by
    calc HeckeWeil.AR.len (m.iso.comp ((F.arr (data.arr f)).comp l.iso.inv))
        = HeckeWeil.AR.len (m.iso.comp ((F.arr (data.arr f)).comp l.iso.inv)).im :=
          (Sheet.Arr.len_im _).symm
      _ = HeckeWeil.AR.len (m.cut (data.cut (fun i => (f i).im))) := by
          rw [← Conjectures.Bsd.W28UpLinkHim data l m hf hOn]
      _ = HeckeWeil.AR.len (data.cut (fun i => (f i).im)) :=
          Conjectures.Bsd.W28MapLinkLenCut m hbound
  have ht := data.cut_len hfit
  simp only [Sheet.Arr.len_im] at ht
  rwa [hlen]
