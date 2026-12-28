import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

noncomputable section

theorem Conjectures.Bsd.ShaAvArenaMixedScreenedAssembly : (∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}], (∃ k : ℝ, 10 ^ 12 ≤ k ∧ ∀ D : Conjectures.Bsd.ShaAvArenaV2.Script, Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites D → Conjectures.Bsd.ShaAvArenaV2.Room D.S D.n → ∃ (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (E : Conjectures.Bsd.ShowCurtain.ScreeningEvidenceFixed S k), Conjectures.Bsd.R12SamOracleShard.Forwards S ∧ (Conjectures.Bsd.R12SamOracleShard.Listen.Receives E.screeningUpstream ∨ ∃ m : Conjectures.Bsd.ShaAvImpossibleV1.Meter (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).State, m.action = (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).motion ∧ ∀ a t, (Conjectures.Bsd.R12SamOracleShard.fold E.screeningUpstream).tape.Cheap (Conjectures.Bsd.ShaAvImpossibleV1.AR.cut (m.dial a) t).val)) → Conjectures.Bsd.R12SamOracleShard.ScreenedStart) := by
  intro _ _ h
  obtain ⟨k, hk, supply⟩ := h
  refine ⟨k, hk, fun D hd room => ?_⟩
  obtain ⟨S, E, hf, hmix⟩ := supply D hd room
  refine ⟨S, E, Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S, hf, ?_⟩
  cases hmix with
  | inl ch => exact Conjectures.Bsd.R12SamOracleShard.Listen.has_dial ch
  | inr hm =>
    obtain ⟨m, act, cheap⟩ := hm
    exact ⟨m, act, cheap⟩

end
