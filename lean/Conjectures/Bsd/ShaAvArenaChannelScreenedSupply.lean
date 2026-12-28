import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve

theorem Conjectures.Bsd.ShaAvArenaChannelScreenedSupply : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], Conjectures.Bsd.R12SamOracleShard.ChannelStart → ∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), Conjectures.Bsd.R12SamOracleShard.Forwards S ∧ Conjectures.Bsd.R12SamOracleShard.HasDial (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream)) := by
  intro _ _ h
  obtain ⟨k, big, supply⟩ := h
  refine ⟨k, big, fun D hd room => ?_⟩
  obtain ⟨S, E, F, hf, ch⟩ := supply D hd room
  exact ⟨S, E, hf, Conjectures.Bsd.R12SamOracleShard.Listen.has_dial ch⟩
