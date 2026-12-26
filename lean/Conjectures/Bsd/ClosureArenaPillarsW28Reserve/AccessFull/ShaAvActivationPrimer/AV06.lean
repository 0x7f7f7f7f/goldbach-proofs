import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV05PrimerAndActivationExact
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL04QuietToBalance

/-! Designated probe accounts on the exact scene.
Adapted from openai/math, ShaAV/SF/Activation/Voucher, Apache-2.0,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

open ShaAvJetsComplete

theorem gauge_inverse {D : Script} (g : Gauge D) :
    ShaInitialV2.W5.GaugeExt.OK g (GaugeExt.B g) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.fits
  exact ⟨GaugeExt.G_good g, GaugeExt.G_pure g, GaugeExt.B_good g, GaugeExt.B_pure g,
    fun r σ => OpAlg.Good.mul (GaugeExt.G_good g r σ) (GaugeExt.B_good g σ),
    fun r σ => OpAlg.pure_mul (GaugeExt.G_pure g r σ) (GaugeExt.B_pure g σ),
    funext (GaugeExt.G_mul_B g), funext (GaugeExt.B_mul_G g), GaugeExt.G0_cost g⟩

def voucherOfWorkshop {q : ℚ} (w : WorkshopV d (scale q)) : VoucherV d q :=
  let v := Classical.choice (ShaActivationLower.Voucher.ofWorkshop d q w)
  ⟨v.w, v.N, v.many, v.dvd, v.fine⟩

def VoucherV.fixedPlan {q : ℚ} (v : VoucherV d q) : Budget.Plan u d.script q :=
  v.plan _ (gauge_inverse v.w.gauge) (ShaActivationLower.Voucher.sized d q).1
    (ShaActivationLower.Voucher.sized d q).2

namespace Budget.Plan
variable {D : Script} {q : ℚ} (p : Plan u D q)

/-- Preserve every field, including the chosen inverse and the mesh. -/
def lower : ShaActivationLower.Budget.Plan u D q :=
  ⟨p.g, p.B, p.ok, p.lo, p.hi, p.N, p.many, p.dvd, p.fine⟩

theorem rampEligible (x : ℝ) (hx : x ∈ Budget.band) : Ramp.Eligible (p.ramp x) :=
  p.lower.eligible hx.1

theorem gaugeBound {C : ℝ} {f : Fee D → ℝ} (hc : 1e30 * C ≤ u.L)
    (ho : GaugeOpening C D f) : p.bill f ≤ 1 :=
  p.opening p.rampEligible p.lower.ratio_bounds.2 hc ho

end Budget.Plan

def accountOfPlans (p : ∀ q, Budget.Plan u d.script q) : GaugeAccountV d where
  bill q := (p q).bill
  isFee q := (p q).bill_isFee
  congr {q} := (p q).bill_congr
  opening hc ho q := (p q).gaugeBound hc ho

theorem gauge_pieces (p : ∀ q, Budget.Plan u d.script q)
    {q : ℚ} {f : Fee d.script → ℝ} (hf : 0 ≤ f)
    (h : (accountOfPlans (d := d) p).bill q f ≤ 21) :
    f (.ordinary (actSlot q)) ≤ scale q * u.L ^ 4 ∧
      (p q).ticket f ≤ scale q * u.L ^ 4 :=
  (p q).pieces_le hf h

end Conjectures.Bsd.ShaAvActivationPrimer
