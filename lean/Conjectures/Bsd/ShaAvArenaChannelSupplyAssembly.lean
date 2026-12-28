import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

theorem Conjectures.Bsd.ShaAvArenaChannelSupplyAssembly : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), Conjectures.Bsd.R12SamOracleShard.Forwards S ∧ Conjectures.Bsd.R12SamOracleShard.Listen.Receives E.screeningUpstream) ↔ Conjectures.Bsd.R12SamOracleShard.ChannelStart) := by
  intro _ _
  constructor
  · rintro ⟨k, big, supply⟩
    refine ⟨k, big, fun D invited room => ?_⟩
    obtain ⟨S, E, forwards, receives⟩ := supply D invited room
    exact ⟨S, E, Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S, forwards, receives⟩
  · rintro ⟨k, big, supply⟩
    refine ⟨k, big, fun D invited room => ?_⟩
    obtain ⟨S, E, -, forwards, receives⟩ := supply D invited room
    exact ⟨S, E, forwards, receives⟩
