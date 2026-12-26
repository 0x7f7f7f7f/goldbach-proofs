import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347PairedTheorySeed :
    (∀ [Conjectures.Bsd.LowerWaveEV1.PairedSeedTheory] (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] (W : Conjectures.Bsd.SeedC03.Coh) (P : Conjectures.Bsd.SeedC04.GoodSet) [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] [W.TorComplete] [W.Scaled] [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Linear Conjectures.Bsd.SeedC03.KB], (∀ c : Conjectures.Bsd.SeedC03.Color, ∀ p ∈ P, Conjectures.Bsd.RadcomC06Faithful.CurveGood (Conjectures.Bsd.RadcomC06Faithful.colorCurve c T.E) p) → (∀ (c : Conjectures.Bsd.SeedC03.Color) (ys : Finset ℕ), 2 ≤ ys.card → (∀ i ∈ ys, Conjectures.Bsd.SeedC03.color i = Conjectures.Bsd.SeedC03.Color.M) → ∃ (K : ℝ) (q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P (Conjectures.Bsd.RadcomC06Faithful.colorCurve c T.E)) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), 0 ≤ K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q ys 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q ys m) → Conjectures.Bsd.LowerWaveEV1.PairedRawSeed T (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W)) := by
  intro _ T _ _ _ W P _ _ _ _ _ _ _ _ _ _ _ hgood hmarker
  exact PairedSeedTheory.seed T W P hgood hmarker
