import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaPriceChannelSupplyAssembly
import Conjectures.Bsd.ShaAvArenaReceivesDialAssembly

theorem Conjectures.Bsd.ShaAvArenaPriceMeterDataChannelAssembly : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), (∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gauge D) {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hs : r.slot ∈ S.menu), Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r → ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r))) ∧ ((∃ m : Conjectures.Bsd.ShaAvImpossibleV1.Meter (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).State, m.action = (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).motion ∧ ∀ a t, (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).tape.Cheap (Conjectures.Bsd.ShaAvImpossibleV1.AR.cut (m.dial a) t).val) ∧ (∃ (G : Conjectures.Bsd.ShaInitialV2.W1.Scale) (κ : Conjectures.Bsd.ShaInitialV2.W2.HX.Sig G) (C : Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal G κ) (V : C.Obj) (d : Conjectures.Bsd.ShaInitialV2.W3.Pod) (_ : Conjectures.Bsd.ShaInitialV2.W2.Testable d.Index) (F : Conjectures.Bsd.R12SamOracleShard.Listen.FieldAt d V), Conjectures.Bsd.R12EngineLift.Flag.LegalField F ∧ V.dim = 1 ∧ ∃ x : d.Input → S.tape.Cut, (∀ a, S.tape.Cheap (x a)) ∧ (∀ a s, Conjectures.Bsd.ShaAvImpossibleV1.AR.len (S.scene (S.tape.sat (x a)) s) ≤ s.val.width * Conjectures.Bsd.ShaAvImpossibleV1.AR.len (x a)) ∧ (∀ a, S.tape.Sp (x a)) ∧ (∀ a b, Conjectures.Bsd.ShaAvImpossibleV1.AR.len (x a ⊓ x b) = Conjectures.Bsd.R12SamOracleShard.Listen.overlap d F a b) ∧ ∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gate) a b, Conjectures.Bsd.R12SamOracleShard.Listen.Move d g a b → (S.tape.act (Conjectures.Bsd.ShaAvArenaV2.Op.gate g)).map (x a) ≤ x b))) ↔ Conjectures.Bsd.R12SamOracleShard.ChannelStart) := by
  intro _ _
  constructor
  · rintro ⟨k, big, supply⟩
    refine Conjectures.Bsd.ShaAvArenaPriceChannelSupplyAssembly.mp ⟨k, big, fun D invited room => ?_⟩
    obtain ⟨S, E, price, meter, data⟩ := supply D invited room
    exact ⟨S, E, price, (Conjectures.Bsd.ShaAvArenaReceivesDialAssembly E.screeningUpstream).mpr ⟨meter, data⟩⟩
  · intro channel
    obtain ⟨k, big, supply⟩ := Conjectures.Bsd.ShaAvArenaPriceChannelSupplyAssembly.mpr channel
    refine ⟨k, big, fun D invited room => ?_⟩
    obtain ⟨S, E, price, receives⟩ := supply D invited room
    obtain ⟨meter, data⟩ := (Conjectures.Bsd.ShaAvArenaReceivesDialAssembly E.screeningUpstream).mp receives
    exact ⟨S, E, price, meter, data⟩
