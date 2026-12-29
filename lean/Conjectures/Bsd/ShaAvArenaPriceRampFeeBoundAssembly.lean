import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

theorem Conjectures.Bsd.ShaAvArenaPriceRampFeeBoundAssembly : (∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C) (hb : Conjectures.Bsd.ShaWearFixed.SquareFixed.ThinBound S C) {g : Conjectures.Bsd.ShaAvArenaV2.Gauge D} {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hr : Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r) (hs : r.slot ∈ S.menu) {x : ℝ} (hx : 0 ≤ x) (hcost : Conjectures.Bsd.ShaInitialV2.W5.ScriptExt.Bop.Costs (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h).A x) (hprice : ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r))), S.fee (Conjectures.Bsd.ShaWearFixed.Ramp.fee r h) ≤ (2 * C + 13) * r.slot.t + x * Conjectures.Bsd.ShaWearFixed.PlateFacts.capacity (S.slot ⟨r.slot, hs⟩)) := by
  intro D S hm C hC hb g B h r hr hs x hx hcost hprice
  have F := Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S
  have he := Conjectures.Bsd.ShaWearFixed.SquareFixed.entry F hm hC hb r hr hs
  have hd := Conjectures.Bsd.ShaWearFixed.SquareFixed.drift F hm r hr hs
  have hp : ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) ≤ ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + x * Conjectures.Bsd.ShaWearFixed.PlateFacts.capacity (S.slot ⟨r.slot, hs⟩) :=
    F.probe_sep_lb ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width hx hcost
  have hg := Conjectures.Bsd.ShaWearFixed.PlateFacts.price_gain_can (S.slot ⟨r.slot, hs⟩) (F.good_web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) r.slot.width
  have hw := Conjectures.Bsd.ShaWearFixed.PlateFacts.price_gain_can (S.slot ⟨r.slot, hs⟩) (F.good_web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) r.slot.width
  have ho : S.ordinary ⟨r.slot, hs⟩ ≤ C * r.slot.t :=
    hb hr.core ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.StampFacts.thin_refl r.slot)
  have hv : (Conjectures.Bsd.ShaWearFixed.Ramp.fee r h).Valid S.menu :=
    hm.symm ▸ Conjectures.Bsd.ShaWearFixed.Ramp.valid_top r h
  have hfe : S.fee (Conjectures.Bsd.ShaWearFixed.Ramp.fee r h) = S.extra ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) :=
    Conjectures.Bsd.ShaWearFixed.CabinetFactsFull.fee_extra S.toCabinetFull (s := ⟨r.slot, hs⟩) (p := Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) hv
  rw [hfe, Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.extra]
  linarith only [hprice, he, hd, hp, hg, hw, ho]
