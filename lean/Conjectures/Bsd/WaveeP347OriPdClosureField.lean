import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347OriPdClosureField :
    (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] [Conjectures.Bsd.LowerWaveEV1.OriPDClosureTheory] {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Ab] [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.ProductLength] {s t : Finset ℕ} {Fn : ℕ → Conjectures.Bsd.TowerUnified.Pen T C} {G : Conjectures.Bsd.TowerUnified.Pen T C} (hs : ∀ i, (Fn i).supp = s) (ht : G.supp = t) (hd : Disjoint s t) (p q : Conjectures.Bsd.SeedC03.HMat ℕ → ℝ) (hp : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → Filter.Tendsto (fun i => ((Fn i).obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk) Filter.atTop (nhds (p W))) (hq : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On (s ∪ t) → Filter.Tendsto (fun i => (((Fn i).obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk) Filter.atTop (nhds (q W))), ∃ A : Conjectures.Bsd.TowerUnified.Pen T C, A.supp = s ∧ (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → (A.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk = p W) ∧ (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On (s ∪ t) → ((A.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk = q W)) := by
  intro _ _ T _ C _ _ _ _ _ _ _ s t Fn G hs ht hd p q hp hq
  exact Conjectures.Bsd.LowerWaveEV1.OriPDClosureTheory.realize hs ht hd p q hp hq
