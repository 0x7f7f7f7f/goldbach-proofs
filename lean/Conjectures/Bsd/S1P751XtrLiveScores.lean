import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.S1P751HxUnitObject
import Conjectures.Bsd.S1P751XtrLiveScores.M09b3PlayScores

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0 -/

theorem Conjectures.Bsd.S1P751XtrLiveScores : (∀ {G H : Conjectures.Bsd.ShaInitialV2.W1.Scale}
    {κ : Conjectures.Bsd.ShaInitialV2.W2.HX.Sig G}
    {μ : Conjectures.Bsd.ShaInitialV2.W2.HX.Sig H}
    {C : Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal G κ}
    (E : Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal H μ)
    [Conjectures.Bsd.R12EngineLift.EngineHxLaws C]
    [Conjectures.Bsd.R12EngineLift.EngineHxLaws E] (O : C.Obj),
    O.dim = 1 → Conjectures.Bsd.ErXtrClean.XTR.ledgerD ≤ G → G ≤ H →
    (∃ V : E.Obj, 0 < V.dim) →
    ∀ (I : Conjectures.Bsd.ShaAvArenaV2.NSA.Obj.{0})
      [Conjectures.Bsd.ShaAvArenaV2.NSA.HFinite I] [Nonempty I]
      (m : Conjectures.Bsd.ShaInitialV2.W3.XTR.Menu I),
      Conjectures.Bsd.ShaInitialV2.W3.XTR.accuracy.Mod
        (Conjectures.Bsd.ShaAvArenaV2.NSA.hlog
          (Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal
            (Conjectures.Bsd.ShaInitialV2.W2.HFinset.card m) + 1)) →
      ∀ (p : Conjectures.Bsd.R12EngineLift.XTR.Player.Prepared O m)
        (act : Conjectures.Bsd.ShaAvArenaV2.NSA.HPerm
          (Conjectures.Bsd.ShaInitialV2.W3.XTR.Packet I) →
          Conjectures.Bsd.ShaAvArenaV2.NSA.HPerm
            (Conjectures.Bsd.ErXtrClean.XTR.Player.RollSpace p.R)),
        Conjectures.Bsd.ErXtrClean.XTR.Player.Performs p.seats act →
        ∃ (W : C.Obj) (X : Conjectures.Bsd.ErXtrClean.XTR.Player.Tok →
          Conjectures.Bsd.ErXtrClean.XTR.Player.RollSpace p.R →
          Conjectures.Bsd.R12EngineLift.Flag W),
          Conjectures.Bsd.R12EngineLift.XTR.Stack O W ∧
          ¬ Conjectures.Bsd.ErXtrClean.XTR.ledgerD.Tiny W.dim.val ∧
          Conjectures.Bsd.R12EngineLift.Flag.LegalField X ∧
          (∀ t i, (X t i).ZOn (-Conjectures.Bsd.ErXtrClean.XTR.Player.pathRad)
            Conjectures.Bsd.ErXtrClean.XTR.Player.pathRad) ∧
          Conjectures.Bsd.R12EngineLift.XTR.Player.ScoredTokens E act m X) := by
  intro G H κ μ C E _ _ O _ hG hGH _ I _ _ m _ p act hperf
  exact Conjectures.Bsd.S1P751XtrLiveScores_aux.PlayCltScores.live_scores_proof hG hGH p hperf
