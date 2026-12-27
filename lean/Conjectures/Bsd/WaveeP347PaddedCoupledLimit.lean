import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347PaddedCoupledLimit :
    (∀ {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Length] (W : ℕ → Conjectures.Bsd.SeedC06.Padded T C) (k : Conjectures.Bsd.SeedC05.Kinds) (p : Conjectures.Bsd.SeedC05.Pairs) (b : ℕ) (Y : Conjectures.Bsd.SeedC04.TensorWalls C) (U : Ultrafilter ℕ) (r : ℕ → ℝ) (c : ℝ), Conjectures.Bsd.LowerWaveEV1.PaddedCoupledLimit W k p b Y U r c → (∀ n : ℕ, Conjectures.Bsd.LowerWaveEV1.PaddedCoupledLaws (W n) k p b Y) ∧ 0 < c ∧ (∀ n : ℕ, 0 < r n) ∧ ∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ p.pad → k.Valid (p.axes b ∪ s) false A → Filter.Tendsto (fun n => r n * ((W n).X s A).rk) U (nhds (((A + c • p.form b).restr (p.axes b ∪ s)).detP))) := by
  intro T C _ _ _ W k p b Y U r c h
  refine ⟨fun n => h.laws n, h.pos, fun n => h.scale n, ?_⟩
  intro s A hs hv
  exact h.tendsto hs hv
