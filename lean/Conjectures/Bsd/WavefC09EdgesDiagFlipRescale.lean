import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09EdgesDiagFlipRescale :
    ((∀ {ι : Type} (Bd : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (r : ι → ℝ) (i j : ι), Bd i i = 0 ∧ star (Bd i j) = Bd j i ∧ (Conjectures.Bsd.LowerWaveFV1.Edges.rescale Bd r) i j = (Conjectures.Bsd.LowerWaveFV1.Packet.biscale (r i) (r j) (Bd i j)) ∧ (Conjectures.Bsd.LowerWaveFV1.Edges.rescale Bd r) i i = 0 ∧ star ((Conjectures.Bsd.LowerWaveFV1.Edges.rescale Bd r) i j) = (Conjectures.Bsd.LowerWaveFV1.Edges.rescale Bd r) j i ∧ Conjectures.Bsd.LowerWaveFV1.Edges.fee Bd i = finsum fun j => (Conjectures.Bsd.LowerWaveFV1.Packet.mass (Bd j i))) ∧ (∀ {ι : Type} {G : Conjectures.Bsd.SeedC07.QGroup} (Ed : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) (i : ι), Ed i i = 0 ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.cost Ed i = finsum fun j => (Ed j i).mass) ∧ ∀ {ι : Type} {M : Type} [AddCommMonoid M] [StarAddMonoid M] (Ed : Conjectures.Bsd.LowerWaveFV1.Edges ι M) (i j : ι), Ed i i = 0 ∧ star (Ed i j) = Ed j i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι Bd r i j
    exact ⟨Bd.diag i, Bd.flip i j, rfl, (Bd.rescale r).diag i,
      (Bd.rescale r).flip i j, rfl⟩
  · intro ι G Ed i
    exact ⟨Ed.diag i, rfl⟩
  · intro ι M _ _ Ed i j
    exact ⟨Ed.diag i, Ed.flip i j⟩
