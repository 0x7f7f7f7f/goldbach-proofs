import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts
import Conjectures.Bsd.ShaAvArenaPriceForwardsAssembly

theorem Conjectures.Bsd.ShaAvArenaPriceChannelSupplyAssembly : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), (∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gauge D) {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hs : r.slot ∈ S.menu), Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r → ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r))) ∧ Conjectures.Bsd.R12SamOracleShard.Listen.Receives E.screeningUpstream) ↔ Conjectures.Bsd.R12SamOracleShard.ChannelStart) := by
  intro _ _
  constructor
  · rintro ⟨k, big, supply⟩
    refine ⟨k, big, fun D invited room => ?_⟩
    obtain ⟨S, E, price, receives⟩ := supply D invited room
    exact ⟨S, E, Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S, (Conjectures.Bsd.ShaAvArenaPriceForwardsAssembly).mp price, receives⟩
  · rintro ⟨k, big, supply⟩
    refine ⟨k, big, fun D invited room => ?_⟩
    obtain ⟨S, E, -, forwards, receives⟩ := supply D invited room
    exact ⟨S, E, (Conjectures.Bsd.ShaAvArenaPriceForwardsAssembly).mpr forwards, receives⟩
