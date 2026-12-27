import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Opening
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Ramp
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PlateFullFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF04StatesAndPrice
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC07CreationAndStripBridge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC08ShowCurtain
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowFull
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12SamOracleShard.Oracle
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12SamOracleShard.ShowFold
import Conjectures.Bsd.ClosureShaAvArenaV2.M03PasAndFlags
import Conjectures.Bsd.ClosureShaAvArenaV2.M04OpAndSpace
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I02FlagsAndMeter
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I05TapeAndOps
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W5OpAndGaugeAnchors
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaFiniteness/Initial/Show, Premiere and the merged p691 square. -/

noncomputable section
namespace Conjectures.Bsd.R12SamOracleShard
open ShaAvArenaV2 ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaInitialV2.Fixed ShaOpsExactSupportsFull ArenaTopClean
open ShowCurtain ShaWearFixed

section Assembly
variable {D : Script} {κ : ℝ} {S : SquareFull D}

theorem menu_top (h : ShaInitialV2.W6.ShowUpstreamFull S) : S.menu = ⊤ :=
  top_unique fun s _ => h.all s

theorem thin (E : ScreeningEvidenceFixed S κ) :
    SquareFixed.ThinBound S (overheadFixed κ) :=
  fun {_} hs t ht => ordinary_le_fixed E.big hs t ht (E.upper_zero t)

def Forwards (S : SquareFull D) : Prop :=
  ∀ (g : ShaAvArenaV2.Gauge D) {B : D.Bop} (h : ShaInitialV2.W5.GaugeExt.OK g B)
    (r : GaugeRamp D g) (hs : r.slot ∈ S.menu), Ramp.Eligible r → SquareFixed.Forward S r h hs

theorem gauge (E : ScreeningEvidenceFixed S κ)
    (F : SquareFixed.GaugeOpeningFacts S) (hf : Forwards S) :
    GaugeOpening (budgetFixed κ) D S.fee :=
  SquareFixed.opening F E.menu_top (overheadFixed_nonneg E.big) (thin E) hf

variable [TapeTheoryFull]

/-- Keep the same square throughout the choice of the closure and the views. -/
def fold (h : ShaInitialV2.W6.ShowUpstreamFull S) : FoldedSqFull D :=
  let p := fold_of_show h
  ⟨S, p.choose, p.choose_spec.choose, p.choose_spec.choose_spec.choose⟩

theorem fold_fine (h : ShaInitialV2.W6.ShowUpstreamFull S) {X : S.tape.Cut}
    (hx : S.Frugal S.tape X) : (fold h).Fine X :=
  (fold_of_show h).choose_spec.choose_spec.choose_spec hx

variable [FlagTheory.{1}]

/-- The gate action preserves cheap cuts, so only the dial cuts must be supplied. -/
theorem eval_cheap (T : FoldedSqFull D) (m : Meter T.State) (act : m.action = T.motion)
    (dial : ∀ a t, T.tape.Cheap (cut (m.dial a) t).val) (z : Chamber) (t : ℝ) :
    T.tape.Cheap (cut (m.eval z) t).val := by
  change T.tape.Cheap (cut (push (m.action z.gate) (m.dial z.vec)) t).val
  rw [ShaOpsV2MainAux.cut_push_riso, act, PriceFixed.Fsq.coe_motion']
  exact PriceFixed.Fsq.cheap_motion' T (dial z.vec t) z.gate

def model (T : FoldedSqFull D) (m : Meter T.State) (act : m.action = T.motion)
    (dial : ∀ a t, T.tape.Cheap (cut (m.dial a) t).val) : ModelFull D where
  toFoldedSqFull := T
  meter := m
  action := act
  cheap_dial := dial
  cheap_eval := eval_cheap T m act dial

def HasDial (T : FoldedSqFull D) : Prop :=
  ∃ m : Meter T.State, m.action = T.motion ∧ ∀ a t, T.tape.Cheap (cut (m.dial a) t).val

theorem model_of_show (h : ShaInitialV2.W6.ShowUpstreamFull S)
    (hm : HasDial (fold h)) :
    ∃ M : ModelFull D, M.toSquareFull = S ∧ M.menu = ⊤ ∧ M.fee = S.fee ∧
      AllSlotsFull M.toFoldedSqFull := by
  obtain ⟨m, act, dial⟩ := hm
  exact ⟨model (fold h) m act dial, rfl, menu_top h, rfl, allSlotsFull _⟩

theorem start_of_screening (E : ScreeningEvidenceFixed S κ)
    (F : SquareFixed.GaugeOpeningFacts S) (hf : Forwards S)
    (hm : HasDial (fold E.screeningUpstream)) :
    ∃ M : ModelFull D, M.menu = ⊤ ∧ GaugeOpening (budgetFixed κ) D M.fee ∧
      AllSlotsFull M.toFoldedSqFull := by
  obtain ⟨M, _, top, fee, full⟩ := model_of_show E.screeningUpstream hm
  exact ⟨M, top, fee.symm ▸ gauge E F hf, full⟩

end Assembly

/-- The scale is chosen before the invited script and its room. -/
def ScreenedStart [TapeTheoryFull] [FlagTheory.{1}] : Prop :=
  ∃ κ : ℝ, 10 ^ 12 ≤ κ ∧ ∀ D : Script, scriptInvites D → Room D.S D.n →
    ∃ (S : SquareFull D) (E : ScreeningEvidenceFixed S κ),
      SquareFixed.GaugeOpeningFacts S ∧ Forwards S ∧ HasDial (fold E.screeningUpstream)

theorem block_of_screened
    (make : ShaInitialV2.W2.Oracle.Ready → ∀ [TapeTheoryFull] [FlagTheory.{1}], ScreenedStart) :
    BlockInitialTheoryFullFixed := by
  intro _ _
  obtain ⟨κ, big, supply⟩ := make Oracle.oracle_ready_w2
  refine ⟨budgetFixed κ, one_le_budgetFixed big, fun D invited room => ?_⟩
  obtain ⟨S, E, F, hf, hm⟩ := supply D invited room
  exact start_of_screening E F hf hm

end Conjectures.Bsd.R12SamOracleShard
end
