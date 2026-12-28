import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

theorem Conjectures.Bsd.ShaAvArenaMixedPriceScreenedAssembly : ((∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), (((∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gauge D) {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hs : r.slot ∈ S.menu), Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r → ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r))) ∧ Conjectures.Bsd.R12SamOracleShard.Listen.Receives E.screeningUpstream) ∨ (Conjectures.Bsd.R12SamOracleShard.Forwards S ∧ (∃ m : Conjectures.Bsd.ShaAvImpossibleV1.Meter (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).State, m.action = (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).motion ∧ ∀ a t, (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).tape.Cheap (Conjectures.Bsd.ShaAvImpossibleV1.AR.cut (m.dial a) t).val)))) → Conjectures.Bsd.R12SamOracleShard.ScreenedStart)) := by
  intro _ _ h
  obtain ⟨k, hk, supply⟩ := h
  refine ⟨k, hk, fun D hd room => ?_⟩
  obtain ⟨S, E, hm⟩ := supply D hd room
  rcases hm with ⟨hprice, hrec⟩ | ⟨hf,m,ha,hc⟩
  · refine ⟨S, E, Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S, ?_, Conjectures.Bsd.R12SamOracleShard.Listen.has_dial hrec⟩
    intro g B h r hs hr
    have hp := hprice g h r hs hr
    have e1 := Conjectures.Bsd.ShaWearFixed.cabinet_price_gain S.toCabinetFull ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) ((Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S).good_probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) r.slot.width
    have e2 := Conjectures.Bsd.ShaWearFixed.PlateFacts.price_gain_can (S.slot ⟨r.slot, hs⟩) ((Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S).good_web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) r.slot.width
    show Conjectures.Bsd.ShaWearFixed.SquareFixed.Forward S r h hs
    unfold Conjectures.Bsd.ShaWearFixed.SquareFixed.Forward
    linarith
  · exact ⟨S, E, Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S, hf, m, ha, hc⟩
