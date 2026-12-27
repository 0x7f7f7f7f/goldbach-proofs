import Mathlib
import Conjectures.Bsd.W28P709RoomTask.RoomLift.Representation
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine

theorem Conjectures.Bsd.PortNeutralCompletion : (by
  classical
  exact ∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (W : Conjectures.Bsd.SeedC03.Coh) [W.Here] [Conjectures.Bsd.RadcomMegaC07C08.CohLinear W Conjectures.Bsd.SeedC03.KB] [W.Dense] [W.Trimmed] [W.Scaled] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {ι : Type} [Small.{1} ι] (U : Ultrafilter ι) [Conjectures.Bsd.RadcomMegaC07C08.FreeUl U], let C := Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => Conjectures.Bsd.RadcomMegaC07C08.cohN W); letI : C.Tensor := Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor; Nonempty C.Ab ∧ C.Complete ∧ ∃ _ : C.Rectangle, C.ProductLength) := by
  classical
  intro _ W _ _ _ _ _ _ ι _ U hfree
  exact ⟨⟨Conjectures.Bsd.DiagFirst.instUPAb⟩,
    Conjectures.Bsd.SpineP677.C10.Canonical.completed U
      (fun _ => Conjectures.Bsd.RadcomMegaC07C08.cohN W) hfree.exists_nat,
    Conjectures.Bsd.DiagFirst.instUPRectangle,
    Conjectures.Bsd.DiagFirst.instUPProductLength⟩
