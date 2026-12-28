import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaChannelSupplyAssembly
import Conjectures.Bsd.ShaAvArenaReceivesDialAssembly

theorem Conjectures.Bsd.ShaAvArenaForwardsMeterDataScreenedChannelAssembly : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), Conjectures.Bsd.R12SamOracleShard.Forwards S ∧ ((∃ m : Conjectures.Bsd.ShaAvImpossibleV1.Meter (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).State, m.action = (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).motion ∧ ∀ a t, (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).tape.Cheap (Conjectures.Bsd.ShaAvImpossibleV1.AR.cut (m.dial a) t).val) ∧ (∃ (G : Conjectures.Bsd.ShaInitialV2.W1.Scale) (κ : Conjectures.Bsd.ShaInitialV2.W2.HX.Sig G) (C : Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal G κ) (V : C.Obj) (d : Conjectures.Bsd.ShaInitialV2.W3.Pod) (_ : Conjectures.Bsd.ShaInitialV2.W2.Testable d.Index) (F : Conjectures.Bsd.R12SamOracleShard.Listen.FieldAt d V), Conjectures.Bsd.R12EngineLift.Flag.LegalField F ∧ V.dim = 1 ∧ ∃ x : d.Input → S.tape.Cut, (∀ a, S.tape.Cheap (x a)) ∧ (∀ a s, Conjectures.Bsd.ShaAvImpossibleV1.AR.len (S.scene (S.tape.sat (x a)) s) ≤ s.val.width * Conjectures.Bsd.ShaAvImpossibleV1.AR.len (x a)) ∧ (∀ a, S.tape.Sp (x a)) ∧ (∀ a b, Conjectures.Bsd.ShaAvImpossibleV1.AR.len (x a ⊓ x b) = Conjectures.Bsd.R12SamOracleShard.Listen.overlap d F a b) ∧ ∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gate) a b, Conjectures.Bsd.R12SamOracleShard.Listen.Move d g a b → (S.tape.act (Conjectures.Bsd.ShaAvArenaV2.Op.gate g)).map (x a) ≤ x b))) ↔ Conjectures.Bsd.R12SamOracleShard.ScreenedStart ∧ Conjectures.Bsd.R12SamOracleShard.ChannelStart) := by
  intro _ _
  constructor
  · intro h
    have hc : Conjectures.Bsd.R12SamOracleShard.ChannelStart := Conjectures.Bsd.ShaAvArenaChannelSupplyAssembly.mp (by
      obtain ⟨k, big, supply⟩ := h
      refine ⟨k, big, fun D hd room => ?_⟩
      obtain ⟨S, E, hf, hm, hdata⟩ := supply D hd room
      exact ⟨S, E, hf, (Conjectures.Bsd.ShaAvArenaReceivesDialAssembly E.screeningUpstream).mpr ⟨hm, hdata⟩⟩)
    exact ⟨Conjectures.Bsd.R12SamOracleShard.screened_of_channel hc, hc⟩
  · intro h
    obtain ⟨k, big, supply⟩ := Conjectures.Bsd.ShaAvArenaChannelSupplyAssembly.mpr h.2
    refine ⟨k, big, fun D hd room => ?_⟩
    obtain ⟨S, E, hf, hr⟩ := supply D hd room
    obtain ⟨hm, hdata⟩ := (Conjectures.Bsd.ShaAvArenaReceivesDialAssembly E.screeningUpstream).mp hr
    exact ⟨S, E, hf, hm, hdata⟩
