import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.S1P751HxUnitObject
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Failure

theorem Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041 : ¬ (∀ {G : Conjectures.Bsd.ShaInitialV2.W1.Scale}
    {κ : Conjectures.Bsd.ShaInitialV2.W2.HX.Sig G}
    {C : Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal G κ}
    [Conjectures.Bsd.R12EngineLift.EngineHxLaws C] (O : C.Obj),
    O.dim = 1 → Conjectures.Bsd.ErXtrClean.XTR.ledgerD ≤ G →
    Conjectures.Bsd.R12EngineLift.XTR.Writes O) := by
  intro writes
  obtain ⟨κ,C,laws,O,one,fail⟩ := WriteObstruction.bad_carrier
  exact fail (@writes _ κ C laws O one (Conjectures.Bsd.R12ArenaStation.scale_le_refl _))
