import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC10LetterFormulas :
    (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (X Y Z : C.Ob) (e : I ≃ K) (e2 : I ⊕ J ≃ K) (emb : I ↪ K) (f : C.Arr), Conjectures.Bsd.LowerWaveFV1.letter X I Y = (Finset.univ.ten fun _ : I => X) * Y ∧ Conjectures.Bsd.LowerWaveFV1.letterRename X e Y = Conjectures.Bsd.SeedC03.Sheet.Ob.reTen (fun _ : K => X) e * Y.id ∧ Conjectures.Bsd.LowerWaveFV1.letterPeel X e2 Y Z = Conjectures.Bsd.SeedC03.Sheet.Ob.splitTen (fun _ : K => X) e2 * (Y * Z).id ∧ Conjectures.Bsd.LowerWaveFV1.letterExtract X emb Y = Conjectures.Bsd.LowerWaveFV1.letterPeel X (Conjectures.Bsd.LowerWaveFV1.Rest.split emb) Y 1 ∧ Conjectures.Bsd.LowerWaveFV1.withCoeff X I f = (Finset.univ.ten fun _ : I => X).id * f) := by
  intro C _ I J K _ _ _ X Y Z e e2 emb f
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
