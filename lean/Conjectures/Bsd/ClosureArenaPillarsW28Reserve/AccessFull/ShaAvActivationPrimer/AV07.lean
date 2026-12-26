import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.ARPortSize
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV06

/-! A port for all stations and the probe, based on openai/math
ShaAV/SF/Jets/Pool and ShaFiniteness/Op/Space, Apache-2.0,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
The cardinal estimates are made on the finite representatives. -/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaAvActivationPrimer

variable {u : ParamV} {d : ActDataV u}

open Filter ShaAvArenaV2.Pas NSA.GermKit ShaAvArenaV2.ShelfModel
open FsRebuildFixed.OpExt


def workshop (d : ActDataV u) (q : ℚ) : WorkshopV d (scale q) :=
  ⟨scale_pos q, Classical.choice (Supply.port d _)⟩

def vouchers (d : ActDataV u) (q : ℚ) : VoucherV d q :=
  voucherOfWorkshop (workshop d q)

def plans (d : ActDataV u) (q : ℚ) : Budget.Plan u d.script q :=
  (vouchers d q).fixedPlan

def gaugeAccount (d : ActDataV u) : GaugeAccountV d :=
  accountOfPlans (plans d)

theorem gauge_opening (d : ActDataV u) {C : ℝ} {f : Fee d.script → ℝ}
    (hc : 1e30 * C ≤ u.L) (ho : GaugeOpening C d.script f) (t : ℚ) :
    (plans d t).bill f ≤ 1 :=
  (gaugeAccount d).opening hc ho t

open ShaOpsExactSupportsFull ShaOpsExactSupportsFull.Assembly ShaInitialV2.Fixed
open ShaAvImpossibleV1.AR ShaAccessExact

local instance NF7 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal7 (a : ActDataV u) : IsGalois ℚ a.K := a.gal

variable [TapeTheoryFull] [FlagTheory.{1}]

lemma bill_budget [PriceTheoryExact] (S : ModelFull d.script) (q : ℚ) :
    (plans d q).bill (hereV (a := d) S).budget = (plans d q).bill S.fee := by
  apply Budget.Plan.bill_congr
  intro b hb
  change S.budget targetMenu b = S.fee b
  rw [ModelFull.budget, ite_eq_left hb]

/-- Tensorization gives the blend estimate for this particular bill. -/
theorem tensorize_account [OpsTheoryExactV2] [ShaAvImpossibleV2.TensorizationV2.{3}]
    (d : ActDataV u) (S₀ : ModelFull d.script) (menu : targetMenu ≤ S₀.menu)
    {C : ℝ} (hc : 1e30 * C ≤ u.L) (ho : GaugeOpening C d.script S₀.fee) :
    ∃ S : ModelFull d.script, targetMenu ≤ S.menu ∧
      ∃ T : TensorModel (hereV (a := d) S), T.Approx (gaugeAccount d).bill := by
  have hs := OpsTheoryExactV2.space (D := d.script) d.arena.unram
    (M := targetMenu) targetMenu_countable.to_subtype
  have init : ∃ w : RequestedModelFull d.script targetMenu,
      ∀ t, (plans d t).bill (hereV (a := d) w.val).budget ≤ 1 :=
    ⟨⟨S₀,menu⟩,fun t => (bill_budget (d := d) S₀ t).le.trans (gauge_opening d hc ho t)⟩
  obtain ⟨w,T,hT⟩ := ShaAvImpossibleV2.TensorizationV2.tensorize hs
    (gaugeAccount d).bill (gaugeAccount d).isFee init
  exact ⟨w.val,w.property,T,hT⟩

end Conjectures.Bsd.ShaAvActivationPrimer
