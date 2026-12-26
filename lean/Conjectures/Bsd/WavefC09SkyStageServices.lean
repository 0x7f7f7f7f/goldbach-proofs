import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyStageServices :
    ((Conjectures.Bsd.LowerWaveFV1.C09StageSpec → Conjectures.Bsd.LowerWaveFV1.C09EnergyTransferTheory → Conjectures.Bsd.LowerWaveFV1.WeaverService → Conjectures.Bsd.LowerWaveFV1.SkyLawService → Conjectures.Bsd.LowerWaveFV1.SkyMatrixService → ∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Core] {G : Conjectures.Bsd.SeedC07.QGroup}, G.Full → ∀ {h : Conjectures.Bsd.LowerWaveFV1.Price G} {a : ℕ}, 0 < a → Conjectures.Bsd.LowerWaveFV1.PacketBound a h → ∃ (L : Conjectures.Bsd.LowerWaveFV1.WeaverSpec W G) (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) (M : Conjectures.Bsd.LowerWaveFV1.Sky.MatrixData S), Conjectures.Bsd.LowerWaveFV1.WeaverLink L S ∧ L.masked ∧ Conjectures.Bsd.LowerWaveFV1.Sky.Laws S ∧ Conjectures.Bsd.LowerWaveFV1.Sky.MatrixLaw S M) ∧ (Conjectures.Bsd.LowerWaveFV1.C09EnergyTransferTheory → Conjectures.Bsd.LowerWaveFV1.WeaverService → Conjectures.Bsd.LowerWaveFV1.SkyLawService → Conjectures.Bsd.LowerWaveFV1.SkyMatrixService → Conjectures.Bsd.LowerWaveFV1.C09StageSpec) ∧ (∀ [Conjectures.Bsd.LowerWaveFV1.WeaverService] {W : Conjectures.Bsd.SeedC03.Coh} [W.Core] {G : Conjectures.Bsd.SeedC07.QGroup}, G.Full → ∀ {h : Conjectures.Bsd.LowerWaveFV1.Price G} {a : ℕ}, 0 < a → Conjectures.Bsd.LowerWaveFV1.PacketBound a h → ∃ (L : Conjectures.Bsd.LowerWaveFV1.WeaverSpec W G) (S : Conjectures.Bsd.LowerWaveFV1.Sky G a), Conjectures.Bsd.LowerWaveFV1.WeaverLink L S ∧ L.masked ∧ Conjectures.Bsd.LowerWaveFV1.Sky.Basic S) ∧ (∀ [Conjectures.Bsd.LowerWaveFV1.SkyLawService] {W : Conjectures.Bsd.SeedC03.Coh} [W.Core] {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} {L : Conjectures.Bsd.LowerWaveFV1.WeaverSpec W G} {S : Conjectures.Bsd.LowerWaveFV1.Sky G a} [Conjectures.Bsd.LowerWaveFV1.Sky.Basic S], Conjectures.Bsd.LowerWaveFV1.WeaverLink L S → Conjectures.Bsd.LowerWaveFV1.Sky.Laws S) ∧ ∀ [Conjectures.Bsd.LowerWaveFV1.SkyMatrixService] {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [Conjectures.Bsd.LowerWaveFV1.Sky.Laws S], ∃ M : Conjectures.Bsd.LowerWaveFV1.Sky.MatrixData S, Conjectures.Bsd.LowerWaveFV1.Sky.MatrixLaw S M) := by
  refine ⟨fun hspec henergy hweaver hlaw hmatrix =>
      hspec henergy hweaver hlaw hmatrix, ?_, ?_, ?_, ?_⟩
  · intro henergy hweaver hlaw hmatrix
    intro _ _ _ _ W _ G hG h a ha hb
    obtain ⟨L, S, hlink, hmasked, hbasic⟩ :=
      hweaver.exists_link (W := W) hG ha hb
    haveI : Sky.Basic S := hbasic
    have hlaws : Sky.Laws S := hlaw.proveLaws hlink
    haveI : Sky.Laws S := hlaws
    obtain ⟨M, hM⟩ := hmatrix.proveMatrix S
    exact ⟨L, S, M, hlink, hmasked, hlaws, hM⟩
  · intro _ W _ G hG h a ha hb
    exact WeaverService.exists_link hG ha hb
  · intro _ W _ G a L S _ h
    exact SkyLawService.proveLaws h
  · intro _ G a S _
    exact SkyMatrixService.proveMatrix S
