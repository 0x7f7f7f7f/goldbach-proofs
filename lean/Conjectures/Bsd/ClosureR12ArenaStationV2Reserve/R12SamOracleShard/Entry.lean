import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Opening
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ConvexAndProd
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC08ShowCurtain
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.W7a_SamGeo
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12SamOracleShard.Listen
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12SamOracleShard.ModelOps
import Conjectures.Bsd.ClosureShaAvArenaV2.M04OpAndSpace
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I02FlagsAndMeter
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2025 OpenAI and 2026 Contributors.
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   EllipticRank/Production and ShaFiniteness/Initial/Premiere.
   A station must still deliver actual squares, ramp comparisons and channels. -/

noncomputable section
namespace Conjectures.Bsd.R12SamOracleShard
open ShaAvArenaV2 ShaAvArenaV2.NSA ShaInitialV2
open RcPortalVerbatim.HXGlobal R12EngineLift
open W1 (Scale)
open W2.HX (Sig)
open W7a.SAM (Clock)

open ShaAvImpossibleV1 ShaAvImpossibleV1.AR ShaInitialV2.Fixed
open ArenaTopClean ShowCurtain ShaWearFixed

/-- The station fixes one scale before receiving any script. -/
def ChannelStart [TapeTheoryFull] [FlagTheory.{1}] : Prop :=
  ∃ κ : ℝ, 10 ^ 12 ≤ κ ∧ ∀ D : Script, scriptInvites D → Room D.S D.n →
    ∃ (S : SquareFull D) (E : ScreeningEvidenceFixed S κ),
      SquareFixed.GaugeOpeningFacts S ∧ Forwards S ∧ Listen.Receives E.screeningUpstream

theorem screened_of_channel [TapeTheoryFull] [FlagTheory.{1}] (h : ChannelStart) : ScreenedStart := by
  obtain ⟨κ, big, supply⟩ := h
  refine ⟨κ, big, fun D hd room => ?_⟩
  obtain ⟨S, E, F, hf, ch⟩ := supply D hd room
  exact ⟨S, E, F, hf, Listen.has_dial ch⟩

end Conjectures.Bsd.R12SamOracleShard
end
