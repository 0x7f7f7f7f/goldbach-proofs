import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09PermSpineLetter :
    ((Conjectures.Bsd.LowerWaveFV1.PermMapTransportSpec ↔ Conjectures.Bsd.SeedC10C13b.HasPerm.MapService → ∀ {C D : Conjectures.Bsd.SeedC03.Sheet} [C.Ab] [C.Length] [C.Complete] [D.Ab] [D.Length] [D.Complete] (G : C.Map D) [G.Total] [G.PP] [G.LengthPreserving], Conjectures.Bsd.SeedC10C13b.HasPerm C → Conjectures.Bsd.SeedC10C13b.HasPerm D) ∧ (Conjectures.Bsd.LowerWaveFV1.C10PermMapAndSpineTheory ↔ Conjectures.Bsd.LowerWaveFV1.PermMapTransportSpec ∧ (Conjectures.Bsd.LowerWaveFV1.C10QueryVarSitesTheory → Conjectures.Bsd.LowerWaveFV1.C10SlotsGatewayAssemblyTheory → Conjectures.Bsd.LowerWaveFV1.C10SpineTarget)) ∧ (Conjectures.Bsd.LowerWaveFV1.WaveFRouteToSpine ↔ Conjectures.Bsd.LowerWaveFV1.C09StageSpec ∧ Conjectures.Bsd.LowerWaveFV1.C10PermMapAndSpineTheory) ∧ (Conjectures.Bsd.LowerWaveFV1.LetterCoherenceSpec ↔ ∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (X : C.Ob) (Y Z : C.Ob) (e : I ≃ K) (e2 : I ⊕ J ≃ K) (emb : I ↪ K) (f : C.Arr), (Conjectures.Bsd.LowerWaveFV1.letterRename X e Y).src = Conjectures.Bsd.LowerWaveFV1.letter X K Y ∧ (Conjectures.Bsd.LowerWaveFV1.letterRename X e Y).tgt = Conjectures.Bsd.LowerWaveFV1.letter X I Y ∧ (Conjectures.Bsd.LowerWaveFV1.letterPeel X e2 Y Z).src = Conjectures.Bsd.LowerWaveFV1.letter X K (Y * Z) ∧ (Conjectures.Bsd.LowerWaveFV1.letterExtract X emb Y).src = Conjectures.Bsd.LowerWaveFV1.letter X K Y ∧ (Conjectures.Bsd.LowerWaveFV1.withCoeff X I f).src = Conjectures.Bsd.LowerWaveFV1.letter X I f.src ∧ (Conjectures.Bsd.LowerWaveFV1.withCoeff X I f).tgt = Conjectures.Bsd.LowerWaveFV1.letter X I f.tgt) ∧ (∀ {I K : Type} (e : I ↪ K) (x : Conjectures.Bsd.LowerWaveFV1.Rest e), Conjectures.Bsd.LowerWaveFV1.Rest.emb e x = x.val ∧ x.val ∉ Set.range e) ∧ ∀ {ι : Type} (U : Ultrafilter ι) [Conjectures.Bsd.LowerWaveFV1.FreeUl U], ∃ n : ι → ℕ, Filter.Tendsto n U Filter.atTop) := by
  refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_⟩
  · intro I K e x
    exact ⟨rfl, x.property⟩
  · intro ι U _
    exact FreeUl.exists_tendsto
