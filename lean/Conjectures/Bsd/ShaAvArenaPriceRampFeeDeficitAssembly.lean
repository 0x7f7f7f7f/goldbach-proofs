import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

-- See SquareFixed.opening in ShaWearFixed/Opening.lean.
-- Keep the difference of gains and the factor nu in the accounting step.
theorem rampDeficitAccounting {C t fee thinPrice probePrice thinGain wideGain probeGain cost : ℝ}
    (ho : fee ≤ C * t) (he : -((C + 1) * t) ≤ thinPrice)
    (hd : wideGain - thinGain ≤ 12 * t)
    (hp : thinPrice + thinGain ≤ probePrice + probeGain + cost) :
    fee - probePrice ≤ (2 * C + 13) * t + cost + (probeGain - wideGain) := by
  linarith only [ho, he, hd, hp]

open Conjectures.Bsd.ShaWearFixed

theorem Conjectures.Bsd.ShaAvArenaPriceRampFeeDeficitAssembly : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C) (hb : Conjectures.Bsd.ShaWearFixed.SquareFixed.ThinBound S C) {g : Conjectures.Bsd.ShaAvArenaV2.Gauge D} {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hr : Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r) (hs : r.slot ∈ S.menu), S.fee (Conjectures.Bsd.ShaWearFixed.Ramp.fee r h) ≤ (2 * C + 13) * r.slot.t + 2 * Conjectures.Bsd.ShaAvArenaV2.NSA.sts (Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal g.J / Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal D.n) * r.slot.nu + (Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.shrink ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) - Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r))))) := by
  intro D S hm C hC hb g B h r hr hs
  have data := Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S
  have first := SquareFixed.entry data hm hC hb r hr hs
  have diff := SquareFixed.drift data hm r hr hs
  have usual : S.ordinary ⟨r.slot, hs⟩ ≤ C * r.slot.t :=
    hb hr.core ⟨r.slot, hs⟩ (StampFacts.thin_refl r.slot)
  have nonneg := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    (r.slot.t_pos.le.trans (Ramp.fits_slot r hr))
  have compare := data.probe_sep_lb ⟨r.slot, hs⟩ (Ramp.probe r h) r.slot.width nonneg h.cost
  have cap : PlateFacts.capacity (S.slot ⟨r.slot, hs⟩) = r.slot.nu := by
    unfold PlateFacts.capacity
    rw [S.slot_vol]
    exact StampFacts.rate_mul r.slot
  rw [cap, cabinet_price_gain S.toCabinetFull ⟨r.slot, hs⟩ (Ramp.probe r h)
    (data.good_probe ⟨r.slot, hs⟩ (Ramp.probe r h)) r.slot.width,
    PlateFacts.price_gain_can _ (data.good_web ⟨r.slot, hs⟩ (Ramp.probe r h).block
      (Ramp.probe r h).thinner) r.slot.width] at compare
  have valid : (Ramp.fee r h).Valid S.menu := hm.symm ▸ Ramp.valid_top r h
  have evalFee : S.fee (Ramp.fee r h) = S.extra ⟨r.slot, hs⟩ (Ramp.probe r h) :=
    CabinetFactsFull.fee_extra S.toCabinetFull (s := ⟨r.slot, hs⟩) (p := Ramp.probe r h) valid
  rw [evalFee, Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.extra]
  exact rampDeficitAccounting usual first diff compare
