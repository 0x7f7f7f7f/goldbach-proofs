import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347PaddedExtension :
    ((∀ [Conjectures.Bsd.LowerWaveEV1.PaddedExtensionCouplingTheory] [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (T : Conjectures.Bsd.SeedC06.Tower) [T.Laws] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear Conjectures.Bsd.SeedC03.KB] {Y : Conjectures.Bsd.SeedC04.TensorWalls C} {pool : Set ℕ} {D₀ : ℕ → ℕ}, Conjectures.Bsd.SeedC04.Sep.CatSep D₀ C → Y.IsStd pool false → Y.Triangle pool → ∀ {z p : Finset ℕ} {c : Conjectures.Bsd.SeedC03.Color}, ↑z ⊆ pool → ↑p ⊆ pool → Disjoint z p → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → {i ∈ pool | Conjectures.Bsd.SeedC03.color i = c}.Infinite → ∃ U : Ultrafilter ℕ, Conjectures.Bsd.RadcomMegaC07C08.FreeUl U ∧ ∃ (_ : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Linear Conjectures.Bsd.SeedC03.KB) (W : Conjectures.Bsd.SeedC06.Padded T (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C))), letI : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Tensor := Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor; W.IsExtension z p (Y.map (Conjectures.Bsd.LowerWaveEV1.upConstMap U C))) ∧ ∀ {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB] (W : Conjectures.Bsd.SeedC06.Padded T C) (k : Conjectures.Bsd.SeedC05.Kinds) (p : Conjectures.Bsd.SeedC05.Pairs) (b : ℕ) (Y : Conjectures.Bsd.SeedC04.TensorWalls C), Conjectures.Bsd.LowerWaveEV1.PaddedCoupledLaws W k p b Y ↔ W.Laws p.pad (fun s => k.dom (p.axes b ∪ s) false) (fun s => k.dom s false) (fun s => k.Allows (p.axes b ∪ s)) Y) := by
  refine ⟨?_, ?_⟩
  · intro _ _ T _ C _ _ _ _ _ _ _ _ Y pool D₀ hsep hstd htri z p c hz hp hd hb hc hinf
    exact PaddedExtensionCouplingTheory.extension T hsep hstd htri hz hp hd hb hc hinf
  · intro T C _ _ W k p b Y
    exact Iff.rfl
