import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagNarrowTensor :
    (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] (U : Ultrafilter ℕ) (l : Finset ℕ) (W : ℕ → Conjectures.Bsd.SeedC04.WallRep C ℤ) (A : Conjectures.Bsd.SeedC03.HMat ℕ) (p : Conjectures.Bsd.SeedC04.Wall ℤ), (Conjectures.Bsd.LowerWaveEV1.diagNarrow U l W).X A = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.ob (fun i => (W i).X (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A)) ∧ (Conjectures.Bsd.LowerWaveEV1.diagNarrow U l W).d p A = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.arr (fun i => (W i).d p (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A))) := by
  intro _ C _ U l W A p
  exact ⟨rfl, rfl⟩
