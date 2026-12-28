import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaScreenedMeterAssembly

theorem Conjectures.Bsd.ShaAvArenaForwardsMeterScreenedAssembly : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), Conjectures.Bsd.R12SamOracleShard.Forwards S ∧ (∃ m : Conjectures.Bsd.ShaAvImpossibleV1.Meter (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).State, m.action = (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).motion ∧ ∀ a t, (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).tape.Cheap (Conjectures.Bsd.ShaAvImpossibleV1.AR.cut (m.dial a) t).val)) ↔ Conjectures.Bsd.R12SamOracleShard.ScreenedStart) := by
  intro _ _
  constructor
  · intro h
    exact Conjectures.Bsd.ShaAvArenaScreenedMeterAssembly h
  · intro h
    obtain ⟨k, big, supply⟩ := h
    refine ⟨k, big, fun D hd room => ?_⟩
    obtain ⟨S, E, _, hf, hm⟩ := supply D hd room
    exact ⟨S, E, hf, hm⟩
