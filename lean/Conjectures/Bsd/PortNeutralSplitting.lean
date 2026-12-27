import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.PortNeutralCompletion
import Conjectures.Bsd.PortNeutralUnitary
import Conjectures.Bsd.PortUnitaryAlignment
import Conjectures.Bsd.PortUnitaryReduction

theorem Conjectures.Bsd.PortNeutralSplitting : (by
  classical
  exact ∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (W : Conjectures.Bsd.SeedC03.Coh) [W.Here] [Conjectures.Bsd.RadcomMegaC07C08.CohLinear W Conjectures.Bsd.SeedC03.KB] [W.Dense] [W.Trimmed] [W.Scaled] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {ι : Type} [Small.{1} ι] (U : Ultrafilter ι) [Conjectures.Bsd.RadcomMegaC07C08.FreeUl U], let C := Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => Conjectures.Bsd.RadcomMegaC07C08.cohN W); letI : C.Tensor := Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor; Conjectures.Bsd.RadcomMegaC07C08.RepSplitting C) := by
  intro _ W _ _ _ _ _ _ ι _ U _
  letI : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U
      (fun _ => Conjectures.Bsd.RadcomMegaC07C08.cohN W)).Tensor :=
    Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor
  obtain ⟨⟨hAb⟩, hComp, hRect, hPL⟩ := Conjectures.Bsd.PortNeutralCompletion W U
  exact Conjectures.Bsd.PortUnitaryReduction
    (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U
      (fun _ => Conjectures.Bsd.RadcomMegaC07C08.cohN W))
    (fun A _ _ _ _ _ _ _ _ =>
      Conjectures.Bsd.PortNeutralUnitary W U A (Conjectures.Bsd.PortUnitaryAlignment A))
