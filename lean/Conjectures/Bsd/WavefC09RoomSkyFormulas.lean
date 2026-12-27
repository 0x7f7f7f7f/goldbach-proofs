import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09RoomSkyFormulas :
    ((∀ {W : Conjectures.Bsd.SeedC03.Coh} {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (r : Conjectures.Bsd.LowerWaveFV1.RoomSpec W G a), Conjectures.Bsd.LowerWaveFV1.Sky.MatrixLaw r.sky r.skyData ∧ 0 < r.limit.beta ∧ ∃ (_ : r.limit.N.Ab) (_ : r.limit.N.Tensor) (_ : r.limit.N.Length) (_ : r.limit.N.Complete), True) ∧ (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) {ι : Type} [Finite ι] (Bd : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ) (p : ι → Conjectures.Bsd.LowerWaveFV1.Packet) (t : ℝ), S.probeLoss Bd k p t = t * S.v Bd k - S.v (Bd.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug k t)) ∧ (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) {ι : Type} [Finite ι] (Ed : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) (w : ι → ℝ), S.raw Ed w = S.vol Ed (w - Ed.cost)) ∧ ∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) {ι : Type} [Finite ι] (Bd : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ), S.v Bd k = S.vol (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.ofPackets Bd G) k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W G a r
    exact ⟨r.skyLaw, r.limit.beta_pos, r.limit.ab, r.limit.tensor,
      r.limit.length, r.limit.complete, trivial⟩
  · intro G a S ι _ Bd k p t
    rfl
  · intro G a S ι _ Ed w
    rfl
  · intro G a S ι _ Bd k
    rfl
