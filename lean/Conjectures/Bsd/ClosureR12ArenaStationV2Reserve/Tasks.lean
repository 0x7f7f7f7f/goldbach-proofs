import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12EngineLift.Engine
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12EngineLift.Operations
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12SamOracleShard.Entry
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12SamOracleShard.ModelOps
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PillarsStitch

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   EllipticRank/XTR and ShaFiniteness/Initial/Premiere on the R12 global
   carrier HXSysGlobal.

   Four public tasks. Each task is a premise of a compiled consumer of the R12
   reduction, written out with no further hypothesis.

   1. HxUnitObjectTask: one global carrier with the engine laws, a unit object
      and a scale above the ledger scale.
   2. XtrReefRoutedTask: the routed reef for every unit object of an engine carrier.
   3. XtrWritesScoresTask: the flag writes and the projected scores for every
      unit object of an engine carrier and every live receiving carrier above it.
      Live means an object of positive dimension. ScoredTokens only tests
      receiver objects of positive dimension, so on a receiver without one the
      projected scores hold with zero flags. V2 excludes such dead receivers.
   4. ChannelStartPremiereTask: the station start of the premiere, one scale for
      all invited scripts, with screening evidence, gauge opening facts, forwards
      and the listening channel on one square.

   Task 4 alone gives the frozen arena theory (arena_of_channel). Its listening
   field uses FieldAt and Listens, not the upstream certificate d.p.Book V.
   Tasks 2 and 3 give a playback for every admissible menu and every live
   receiver (xtrPlayback_of_tasks). With task 1 they give a realized unit object
   (xtrRealized_of_tasks). XtrPlayback and XtrRealized are intermediate R12
   targets over HxUnitObjectTask, not verbatim fields of the upstream premiere.
   The receiver scale premise stays G ≤ H. The upstream G < H would exclude the
   self receiver E = C at H = G that xtrRealized_of_tasks uses. -/

noncomputable section

namespace Conjectures.Bsd.R12ArenaStation

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open W1 (Scale)
open W2.HX (Sig)
open W3.XTR (Menu accuracy)
open ErXtrClean.XTR (ledgerD)

/-! ## The four public tasks -/

/-- Public task 1. A global carrier with the engine laws and a unit object,
    on a scale above the ledger scale. -/
def HxUnitObjectTask : Prop :=
  ∃ (G : Scale) (κ : Sig G) (C : HXSysGlobal G κ),
    EngineHxLaws C ∧ ledgerD ≤ G ∧ ∃ O : C.Obj, O.dim = 1

/-- Public task 2. The routed reef for every unit object of an engine carrier. -/
def XtrReefRoutedTask : Prop :=
  ∀ {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] (O : C.Obj),
    O.dim = 1 → ledgerD ≤ G → XTR.Reef.Routed O

/-- Public task 3. The flag writes and the projected scores for every unit object
    and every live receiver, one with an object of positive dimension. -/
def XtrWritesScoresTask : Prop :=
  ∀ {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} (E : HXSysGlobal H μ)
    [EngineHxLaws C] [EngineHxLaws E] (O : C.Obj),
    O.dim = 1 → ledgerD ≤ G → G ≤ H → (∃ V : E.Obj, 0 < V.dim) →
      XTR.Writes O ∧ XTR.Player.ProjectedScores O E

/-- Public task 4. The station start of the premiere on the channel. -/
def ChannelStartPremiereTask : Prop :=
  ∀ [ShaAvImpossibleV1.TapeTheoryFull] [ShaAvImpossibleV1.FlagTheory.{1}],
    R12SamOracleShard.ChannelStart

/-! ## Outputs -/

/-- A request with a playback for every admissible menu and every live receiver. -/
def XtrPlayback : Prop :=
  ∀ {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} (E : HXSysGlobal H μ)
    [EngineHxLaws C] [EngineHxLaws E] (O : C.Obj),
    O.dim = 1 → ledgerD ≤ G → G ≤ H → (∃ V : E.Obj, 0 < V.dim) →
    ∀ (I : Obj.{0}) [HFinite I] [Nonempty I],
      accuracy.Mod (hnatToReal (hcard I)) → ∀ m : Menu I,
      accuracy.Mod (hlog (hnatToReal (W2.HFinset.card m) + 1)) →
      ∃ d : XTR.Player.Request O, Nonempty (XTR.Player.Playback E m d)

/-- A concrete unit object of an engine carrier that is routed, writes and scores. -/
def XtrRealized : Prop :=
  ∃ (G : Scale) (κ : Sig G) (C : HXSysGlobal G κ),
    EngineHxLaws C ∧ ledgerD ≤ G ∧ ∃ O : C.Obj, O.dim = 1 ∧
      XTR.Reef.Routed O ∧ XTR.Writes O ∧ XTR.Player.ProjectedScores O C

/-! ## Consumers -/

/-- Every scale lies above itself. -/
theorem scale_le_refl (G : Scale) : G ≤ G := by
  show ∃ n : ℕ, |G.v| ≤ max 2 |G.v| ^ n * |(1 : Hy ℝ)|
  exact ⟨1, by rw [pow_one, abs_one, mul_one]; exact le_max_right _ _⟩

/-- A unit object makes its own carrier a live receiver. -/
theorem live_of_unit {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {O : C.Obj}
    (dim : O.dim = 1) : ∃ V : C.Obj, 0 < V.dim :=
  ⟨O, by rw [dim]; exact zero_lt_one⟩

theorem xtrPlayback_of_tasks (routed : XtrReefRoutedTask) (scores : XtrWritesScoresTask) :
    XtrPlayback := by
  intro G H κ μ C E lC lE O dim lo hi live I fin ne small m fee
  obtain ⟨writes, sc⟩ := scores E O dim lo hi live
  exact XTR.Player.playback_of_routes_and_scores dim (routed O dim lo) writes lo hi sc
    I small m fee

theorem xtrRealized_of_tasks (unit : HxUnitObjectTask) (routed : XtrReefRoutedTask)
    (scores : XtrWritesScoresTask) : XtrRealized := by
  obtain ⟨G, κ, C, laws, lo, O, dim⟩ := unit
  obtain ⟨writes, sc⟩ := scores C O dim lo (scale_le_refl G) (live_of_unit dim)
  exact ⟨G, κ, C, laws, lo, O, dim, routed O dim lo, writes, sc⟩

/-- Task 4 alone closes the frozen arena theory. -/
theorem arena_of_channel (task : ChannelStartPremiereTask) : BlockArenaTheory := by
  apply ShaAvArenaV2ArenaTheory_of_initial
  apply R12SamOracleShard.block_of_screened
  intro _ _ _
  exact R12SamOracleShard.screened_of_channel task

/-! ## Stitch -/

/-- The four public tasks give the frozen arena theory, the XTR playback and a
    concrete realized unit object, with no further hypothesis. -/
theorem stitch_of_public_tasks
    (unit : HxUnitObjectTask) (routed : XtrReefRoutedTask)
    (scores : XtrWritesScoresTask) (channel : ChannelStartPremiereTask) :
    BlockArenaTheory ∧ XtrPlayback ∧ XtrRealized :=
  ⟨arena_of_channel channel, xtrPlayback_of_tasks routed scores,
    xtrRealized_of_tasks unit routed scores⟩

end Conjectures.Bsd.R12ArenaStation

end
