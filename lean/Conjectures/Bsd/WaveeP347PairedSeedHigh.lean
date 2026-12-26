import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347PairedSeedHigh :
    ((∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Length] (F : Conjectures.Bsd.TowerUnified.Pen T C) (p : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos), Conjectures.Bsd.LowerWaveEV1.PairedHigh F p → F.supp = Conjectures.Bsd.LowerWaveEV1.pairedMarks p ∧ F.dom = (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ) '' Conjectures.Bsd.LowerWaveEV1.pairedHigh p ∧ ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, A ∈ Conjectures.Bsd.LowerWaveEV1.pairedHigh p → Conjectures.Bsd.LowerWaveEV1.hmatDiag A → (F.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ A)).rk = Conjectures.Bsd.LowerWaveEV1.pairedWeight p A) ∧ (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) (C : Conjectures.Bsd.SeedC03.Sheet) [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Length], Conjectures.Bsd.LowerWaveEV1.PairedRawSeed T C ↔ (∃ delta : ℝ, 0 < delta) ∧ (∀ c : Conjectures.Bsd.SeedC03.Color, ∃ (e f : Conjectures.Bsd.C06StageSig.Face), e.shape = ⟨Conjectures.Bsd.TowerUnified.ColorEquiv c, Conjectures.Bsd.SeedEcTower.Color.M⟩ ∧ f.shape = ⟨Conjectures.Bsd.TowerUnified.ColorEquiv c, Conjectures.Bsd.SeedEcTower.Color.M⟩ ∧ Disjoint e.supp f.supp) ∧ ∀ p : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos, p.Nonempty → ∃ F : Conjectures.Bsd.TowerUnified.Pen T C, Conjectures.Bsd.LowerWaveEV1.PairedHigh F p) ∧ ∀ (p : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos) (A : Conjectures.Bsd.SeedC03.HMat ℕ), Conjectures.Bsd.LowerWaveEV1.pairedHigh p = {A | (A - (100 : ℝ) • Conjectures.Bsd.SeedC03.HMat.diagId (Conjectures.Bsd.LowerWaveEV1.pairedMarks p)).PosDefOn (Conjectures.Bsd.LowerWaveEV1.pairedMarks p)} ∧ Conjectures.Bsd.LowerWaveEV1.pairedWeight p A = ∏ x ∈ p, (A.diagonal x.b + A.diagonal x.a) ∧ ∀ y ∈ p, y.a ≠ y.b ∧ Conjectures.Bsd.SeedC03.color y.b = Conjectures.Bsd.SeedC03.Color.M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T C _ _ F p h
    refine ⟨h.supp, h.dom, ?_⟩
    intro A hA hd
    exact h.diag hA hd
  · intro T C _ _
    exact Iff.rfl
  · intro p A
    refine ⟨rfl, rfl, ?_⟩
    intro y _
    exact ⟨y.ne, y.color_b⟩
