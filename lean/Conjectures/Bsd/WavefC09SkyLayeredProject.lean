import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyLayeredProject :
    ((∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [Conjectures.Bsd.LowerWaveFV1.Sky.Layered S] {ι : Type} [Finite ι] (i : ι) (Ed Fd : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) (hE : Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All S.regular Ed) (hF : Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc Fd) (hEF : Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All S.regular (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge Ed Fd)) (hoff : Conjectures.Bsd.LowerWaveFV1.ProfileEdges.erase Fd i = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge) (p p' : ι → Conjectures.Bsd.SeedC08.Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i)) (hsame : ∀ j, j ≠ i → p' j = p j) (hle : p i ≤ p' i) (hrect : ∀ j, j ≠ i → (Conjectures.Bsd.SeedC08.Profile.Rect (p j) (Fd i j) (p' i - p i))) (w : ι → ℝ) {W : ℝ} (hW : (p' i).mass < W), S.raw (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug Ed p) (Conjectures.Bsd.LowerWaveFV1.vaug w W) - S.raw (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug Ed p') (Conjectures.Bsd.LowerWaveFV1.vaug w W) ≤ MeasureTheory.integral (S.layer W (p i) (p' i)) (fun x => S.raw (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge Ed Fd) (w + Conjectures.Bsd.LowerWaveFV1.atOne i x))) ∧ ∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [Conjectures.Bsd.LowerWaveFV1.Sky.Laws S], Conjectures.Bsd.LowerWaveFV1.Sky.Basic S ∧ Conjectures.Bsd.LowerWaveFV1.Sky.Layered S) := by
  refine ⟨?_, ?_⟩
  · intro G a S _ ι _ i Ed Fd hE hF hEF hoff p p' hp hp' hsame hle hrect w W hW
    exact Sky.Layered.project (S := S) i Ed Fd hE hF hEF hoff p p' hp hp'
      hsame hle hrect w hW
  · intro G a S _
    exact ⟨inferInstance, inferInstance⟩
