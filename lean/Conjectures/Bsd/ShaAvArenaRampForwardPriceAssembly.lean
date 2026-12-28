import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

theorem Conjectures.Bsd.ShaAvArenaRampForwardPriceAssembly : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} {S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D} (g : Conjectures.Bsd.ShaAvArenaV2.Gauge D) {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hs : r.slot ∈ S.menu), Conjectures.Bsd.ShaWearFixed.SquareFixed.Forward S r h hs → ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)))) := by
  intro D S g B h r hs hf
  have F := Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S
  unfold Conjectures.Bsd.ShaWearFixed.SquareFixed.Forward at hf
  rw [Conjectures.Bsd.ShaWearFixed.cabinet_price_gain S.toCabinetFull
      ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)
      (F.good_probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) r.slot.width,
    Conjectures.Bsd.ShaWearFixed.PlateFacts.price_gain_can _
      (F.good_web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r)
        (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) r.slot.width]
  linarith only [hf]
