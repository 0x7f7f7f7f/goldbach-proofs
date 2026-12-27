import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagSpectatorSplit :
    (∀ {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB] (r t : Finset ℕ) (Y : Conjectures.Bsd.SeedC04.TensorWalls C) (S : C.Ob) (m n : Conjectures.Bsd.SeedC06.MarkMap T C), Conjectures.Bsd.LowerWaveEV1.DiagSpectator r t Y S m n → S.rk = 1 ∧ ∀ (A B H : Conjectures.Bsd.SeedC03.HMat ℕ) (u : T.A), (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid B → (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid H → u ∈ T.H H → (S.id * Y.mul r t (A + H) B).comp (m H A u * (Y.X t B).id) = (n H (A + B) u).comp (S.id * Y.mul r t A B)) := by
  intro T C _ _ _ r t Y S m n h
  exact ⟨h.rk, fun A B H u hA hB hH hu => h.split hA hB hH hu⟩
