import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

-- SPDX-License-Identifier: Apache-2.0
-- Ordinary and capacity estimates adapted from ShaWearFixed/Opening.lean,
-- Goldbach BSD archive based on openai/math (25d68c071b48).
-- Retain the original prices through the last comparison at the wider web.
open Conjectures.Bsd Conjectures.Bsd.ShaWearFixed
open ShaAvArenaV2 ShaAvArenaV2.NSA ShaAvImpossibleV1 ShaAvImpossibleV1.AR
theorem Conjectures.Bsd.ShaAvArenaPriceOpeningAssembly : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C) (hb : Conjectures.Bsd.ShaWearFixed.SquareFixed.ThinBound S C) (hp : ∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gauge D) {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hs : r.slot ∈ S.menu), Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r → ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r))), Conjectures.Bsd.ShaWearFixed.GaugeOpening (2 * C + 15) D S.fee)) := by
  intro D S hm C hC hb hp
  have ok (s : Stamp) : s ∈ S.menu := hm.symm ▸ Ramp.mem_top s
  constructor
  · intro t ht
    exact (CabinetFactsFull.fee_ordinary S.toCabinetFull ⟨t, ok t⟩).le.trans
      ((hb ht ⟨t, ok t⟩ (StampFacts.thin_refl t)).trans
        (mul_le_mul_of_nonneg_right (by linarith) t.t_pos.le))
  intro g B h r hr
  have hs := ok r.slot
  have hprice := hp g h r hs hr
  have hj : r.slot.t ≤ sts (hnatToReal g.J / hnatToReal D.n) := Ramp.fits_slot r hr
  have hx : 0 ≤ 2 * sts (hnatToReal g.J / hnatToReal D.n) := by linarith [r.slot.t_pos]
  have hcap : PlateFacts.capacity (S.slot ⟨r.slot, hs⟩) = r.slot.nu := by
    unfold PlateFacts.capacity
    rw [S.slot_vol]
    exact StampFacts.rate_mul r.slot
  have cap := mul_le_of_le_one_right hx (StampFacts.core_nu hr.core)
  have scale := mul_le_mul_of_nonneg_left hj hC
  have facts := ShaAvArenaGaugeOpeningFacts S
  have lower := SquareFixed.entry facts hm hC hb r hr hs
  have upper := facts.probe_sep_lb ⟨_,hs⟩ (Ramp.probe r h) r.slot.width hx h.cost
  rw [hcap] at upper
  have f := cabinet_price_gain S.toCabinetFull ⟨_,hs⟩ (Ramp.probe r h)
    (facts.good_probe ⟨_,hs⟩ (Ramp.probe r h)) r.slot.width
  have web := PlateFacts.price_gain_can _
    (facts.good_web ⟨_,hs⟩ (Ramp.bands r) r.thinner) r.slot.width
  have wide := PlateFacts.price_gain_can _
    (facts.good_web ⟨_,hs⟩ (Ramp.bands r) (Ramp.wider r)) r.slot.width
  have bound := web.ge.trans upper
  have drift := SquareFixed.drift facts hm r hr hs
  have o := hb hr.core ⟨r.slot,hs⟩ (StampFacts.thin_refl r.slot)
  have hv : (Ramp.fee r h).Valid S.menu := hm.symm ▸ Ramp.valid_top r h
  have fe : S.fee (Ramp.fee r h) = S.extra ⟨r.slot,hs⟩ (Ramp.probe r h) :=
    CabinetFactsFull.fee_extra S.toCabinetFull (s:=⟨_,hs⟩) (p:=Ramp.probe r h) hv
  rw [fe, ShaAvImpossibleV1.CabinetFull.extra]
  linarith only [o,lower,bound,drift,hprice,wide,f,hj,scale,cap]
