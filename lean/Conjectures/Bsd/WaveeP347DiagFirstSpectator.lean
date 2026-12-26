import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagFirstSpectator :
    ((∀ [Conjectures.Bsd.LowerWaveEV1.DiagonalFirstCouplingTheory] [Conjectures.Bsd.SeedC03.Sheet.UPTheory] {T : Conjectures.Bsd.SeedC06.Tower} [T.Laws] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear Conjectures.Bsd.SeedC03.KB] {l r t : Finset ℕ} {Y : Conjectures.Bsd.SeedC04.TensorWalls C} {pool : Set ℕ} {U : Ultrafilter ℕ} [(Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Linear Conjectures.Bsd.SeedC03.KB] {W : Conjectures.Bsd.SeedC06.Padded T (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C))}, Conjectures.Bsd.SeedC06.Diagonal.Pairable l r → Disjoint l t → Disjoint r t → ↑(r ∪ t) ⊆ pool → Y.IsStd pool false → (letI : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Tensor := Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor; W.IsExtension l (r ∪ t) (Y.map (Conjectures.Bsd.LowerWaveEV1.upConstMap U C))) → Conjectures.Bsd.LowerWaveEV1.HasDiagSpectator T r t Y) ∧ (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Ab] [C.Linear Conjectures.Bsd.SeedC03.KB] (T : Conjectures.Bsd.SeedC06.Tower) (r t : Finset ℕ) (Y : Conjectures.Bsd.SeedC04.TensorWalls C), Conjectures.Bsd.LowerWaveEV1.HasDiagSpectator T r t Y ↔ ∃ U : Ultrafilter (ℕ × ℕ), Conjectures.Bsd.RadcomMegaC07C08.FreeUl U ∧ ∃ (_ : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Linear Conjectures.Bsd.SeedC03.KB) (S : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Ob) (m n : Conjectures.Bsd.SeedC06.MarkMap T (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C))), letI : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Tensor := Conjectures.Bsd.RadcomMegaC07C08.UPP.instUPTensor; Conjectures.Bsd.LowerWaveEV1.DiagSpectator r t (Y.map (Conjectures.Bsd.LowerWaveEV1.upConstMap U C)) S m n) ∧ ∀ {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB] (r t : Finset ℕ) (Y : Conjectures.Bsd.SeedC04.TensorWalls C) (S : C.Ob) (m n : Conjectures.Bsd.SeedC06.MarkMap T C), Conjectures.Bsd.LowerWaveEV1.DiagSpectator r t Y S m n → S.rk = 1 ∧ Conjectures.Bsd.LowerWaveEV1.DiagActs r r (Conjectures.Bsd.LowerWaveEV1.diagTensor S (Y.wall r)) m ∧ Conjectures.Bsd.LowerWaveEV1.DiagActs (r ∪ t) r (Conjectures.Bsd.LowerWaveEV1.diagTensor S (Y.wall (r ∪ t))) n ∧ ∀ {A Bv H : Conjectures.Bsd.SeedC03.HMat ℕ} {u : T.A}, (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid Bv → (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid H → u ∈ T.H H → (S.id * Y.mul r t (A + H) Bv).comp (m H A u * (Y.X t Bv).id) = (n H (A + Bv) u).comp (S.id * Y.mul r t A Bv)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ T _ C _ _ _ _ _ _ _ _ l r t Y pool U _ W hp h1 h2 h3 h4 h5
    exact DiagonalFirstCouplingTheory.transfer hp h1 h2 h3 h4 h5
  · intro _ C _ _ _ _ _ _ T r t Y
    exact Iff.rfl
  · intro T C _ _ _ r t Y S m n h
    refine ⟨h.rk, h.short, h.long, ?_⟩
    intro A Bv H u hA hB hH hu
    exact h.split hA hB hH hu
