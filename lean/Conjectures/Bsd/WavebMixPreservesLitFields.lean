import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixPreservesLitFields :
    (∀ (W V : Conjectures.Bsd.SeedC03.Coh) [W.Strict] [V.Strict] (g : Conjectures.Bsd.SeedC03.Ground) (F : W.Map V) (L : Conjectures.Bsd.MegaC14C15.Coh.Lit W g) (M : Conjectures.Bsd.MegaC14C15.Coh.Lit V g) (X Y : Conjectures.Bsd.MegaC14C15.Mold) (A : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y) (d : Conjectures.Bsd.MegaC14C15.Bill), Conjectures.Bsd.MegaC14C15.Coh.PreservesLit F L M → (L.ultra = M.ultra ∧ (X.Good g → F.c.ob (L.obj X) = M.obj X) ∧ (Conjectures.Bsd.MegaC14C15.Mold.Mat.Global g A → F.g.arr (L.map A) = M.map A) ∧ (d.Over g → F.c.ob (L.line d) = M.line d))) := by
  intro W V _ _ g F L M X Y A d h
  exact ⟨h.ultra, h.obj, h.map, h.line⟩
