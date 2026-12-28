import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

theorem Conjectures.Bsd.ShaAvArenaGaugeEntryDriftAssembly : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (hm : S.menu = ⊤) (C : ℝ) (hC : 0 ≤ C) (hb : Conjectures.Bsd.ShaWearFixed.SquareFixed.ThinBound S C) {g : Conjectures.Bsd.ShaAvArenaV2.Gauge D} (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hr : Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r) (hs : r.slot ∈ S.menu), -((C + 1) * r.slot.t) ≤ ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) ∧ Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) - Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) ≤ 12 * r.slot.t)) := by
  intro D S hm C hC hb g r hr hs
  have F := Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S
  exact ⟨Conjectures.Bsd.ShaWearFixed.SquareFixed.entry F hm hC hb r hr hs,
    Conjectures.Bsd.ShaWearFixed.SquareFixed.drift F hm r hr hs⟩
