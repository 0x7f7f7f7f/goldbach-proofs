import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

noncomputable section

theorem Conjectures.Bsd.ShaAvArenaScreenedStartAssembly : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), Conjectures.Bsd.R12SamOracleShard.Forwards S ∧ Conjectures.Bsd.R12SamOracleShard.HasDial (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream)) → Conjectures.Bsd.R12SamOracleShard.ScreenedStart) := by
  intro _ _ h
  obtain ⟨k, hk, supply⟩ := h
  refine ⟨k, hk, fun D hd room => ?_⟩
  obtain ⟨S, E, hf, hm⟩ := supply D hd room
  exact ⟨S, E, Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S, hf, hm⟩

end
