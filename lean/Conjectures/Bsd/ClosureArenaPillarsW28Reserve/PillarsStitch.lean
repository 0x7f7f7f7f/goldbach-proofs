import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR07Padding
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV10cActivateFromPrimer
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV09PrimerFromPrepared
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FromShaExactSupportsV2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC08ShowCurtain
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC04ViaComplete
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.WrapArc.WA01InitialWrapArc
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP01OraclePartA1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP02OraclePartA2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP03EngineBase1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP04EngineBase2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP05EngineBase3
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP06EngineBase4
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP07EngineBase5
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP08StdFont1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP09StdFont2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP10StdFont3
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP11PlateCastPipes
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse06
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse07RacksFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM08

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

theorem Conjectures.Bsd.ShaAvArenaV2ArenaTheory_conditional
    (hInit : Conjectures.Bsd.ArenaTopClean.BlockInitialTheoryFullFixed)
    (hRebuild : Conjectures.Bsd.ArenaTopClean.BlockRebuildTheoryFullFixed)
    (hMainAux : Conjectures.Bsd.ArenaTopClean.BlockOpsMainAuxV2FullExact)
    (hAcc : Conjectures.Bsd.ArenaTopClean.BlockAccessVFullExact) :
    Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory :=
  Conjectures.Bsd.ArenaTopClean.FromShaExactSupportsV2.blockArenaTheory_of_fullExactSupports
    hInit hRebuild hMainAux hAcc

namespace Conjectures.Bsd.ArenaTopClean

/-- Main and auxiliary comparisons use the branchwise probe estimate. -/
theorem blockMainAuxFull : BlockOpsMainAuxV2FullExact := by
  intro _ _ _ r D p hp M hc
  letI : Conjectures.Bsd.ShaOpsSweetspotV2.RebuildTheoryFull := rebuildTheory_of_full r
  exact Conjectures.Bsd.ShaOpsV2MainAux.blockOpsMainAuxV2FullExact (D := D) hp hc

end Conjectures.Bsd.ArenaTopClean

theorem Conjectures.Bsd.ShaAvArenaV2ArenaTheory_of_initial_rebuild_access
    (hInit : Conjectures.Bsd.ArenaTopClean.BlockInitialTheoryFullFixed)
    (hRebuild : Conjectures.Bsd.ArenaTopClean.BlockRebuildTheoryFullFixed)
    (hAcc : Conjectures.Bsd.ArenaTopClean.BlockAccessVFullExact) :
    Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory :=
  Conjectures.Bsd.ShaAvArenaV2ArenaTheory_conditional hInit hRebuild
    Conjectures.Bsd.ArenaTopClean.blockMainAuxFull hAcc

/-- The rebuild premise is discharged by `FRCoarse07RacksFull`; only the
initial and access premises remain. -/
theorem Conjectures.Bsd.ShaAvArenaV2ArenaTheory_of_initial_access
    (hInit : Conjectures.Bsd.ArenaTopClean.BlockInitialTheoryFullFixed)
    (hAcc : Conjectures.Bsd.ArenaTopClean.BlockAccessVFullExact) :
    Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory :=
  Conjectures.Bsd.ShaAvArenaV2ArenaTheory_of_initial_rebuild_access hInit
    Conjectures.Bsd.ArenaTopClean.blockRebuildTheoryFullFixed hAcc

open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.ShaOpsExactSupportsFull

theorem Conjectures.Bsd.ShaAvArenaV2ArenaTheory_of_initial_primer
    (hInit : Conjectures.Bsd.ArenaTopClean.BlockInitialTheoryFullFixed)
    (p : [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] →
      Conjectures.Bsd.ShaAvActivationPrimer.PrimerTheoryV) :
    Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory :=
  Conjectures.Bsd.ShaAvArenaV2ArenaTheory_of_initial_access hInit
    (Conjectures.Bsd.ArenaTopClean.blockAccessVFullExact_of_primer p)

theorem Conjectures.Bsd.ArenaTopClean.blockAccessVFullExact :
    Conjectures.Bsd.ArenaTopClean.BlockAccessVFullExact := by
  intro _ _ _
  exact Conjectures.Bsd.ArenaTopClean.accessVFullExact_of_primer

theorem Conjectures.Bsd.ShaAvArenaV2ArenaTheory_of_initial
    (hInit : Conjectures.Bsd.ArenaTopClean.BlockInitialTheoryFullFixed) :
    Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory :=
  Conjectures.Bsd.ShaAvArenaV2ArenaTheory_of_initial_access hInit
    Conjectures.Bsd.ArenaTopClean.blockAccessVFullExact
