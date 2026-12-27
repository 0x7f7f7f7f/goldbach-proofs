import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixMoldGoodFields :
    (∀ (g : Conjectures.Bsd.SeedC03.Ground) (X Y : Conjectures.Bsd.MegaC14C15.Mold) (A : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y) (k : ℕ) (n : ℕ → ℕ), (Conjectures.Bsd.MegaC14C15.Mold.Fits k n ↔ ∃ C : ℕ, Filter.Eventually (fun D => n D ≤ C * (D ^ 2) ^ k) Conjectures.Bsd.SeedEcTower.divFilter) ∧ Conjectures.Bsd.MegaC14C15.Mold.Good g 1 ∧ Conjectures.Bsd.MegaC14C15.Mold.Good g Conjectures.Bsd.MegaC14C15.Mold.block ∧ (Conjectures.Bsd.MegaC14C15.Mold.Good g (X + Y) ↔ Conjectures.Bsd.MegaC14C15.Mold.Good g X ∧ Conjectures.Bsd.MegaC14C15.Mold.Good g Y ∧ Conjectures.Bsd.MegaC14C15.Mold.grade X = Conjectures.Bsd.MegaC14C15.Mold.grade Y) ∧ (Conjectures.Bsd.MegaC14C15.Mold.Good g (X * Y) ↔ Conjectures.Bsd.MegaC14C15.Mold.Good g X ∧ Conjectures.Bsd.MegaC14C15.Mold.Good g Y) ∧ (Conjectures.Bsd.MegaC14C15.Mold.Mat.Good g A → Conjectures.Bsd.MegaC14C15.Mold.Good g X ∧ Conjectures.Bsd.MegaC14C15.Mold.Good g Y ∧ Conjectures.Bsd.MegaC14C15.Mold.grade X = Conjectures.Bsd.MegaC14C15.Mold.grade Y ∧ Conjectures.Bsd.MegaC14C15.Budget.Based g (Conjectures.Bsd.MegaC14C15.Budget.entries A) ∧ Filter.Eventually (fun D => Conjectures.Bsd.MegaC14C15.Mold.id Y D * A D = A D) Conjectures.Bsd.SeedEcTower.divFilter ∧ Filter.Eventually (fun D => A D * Conjectures.Bsd.MegaC14C15.Mold.id X D = A D) Conjectures.Bsd.SeedEcTower.divFilter) ∧ (Conjectures.Bsd.MegaC14C15.Mold.Mat.Global g A → Conjectures.Bsd.MegaC14C15.Mold.Mat.Good g A ∧ ∃ d : Conjectures.Bsd.MegaC14C15.Bill, Conjectures.Bsd.MegaC14C15.Budget.Pays d (Conjectures.Bsd.MegaC14C15.Budget.entries A))) := by
  intro g X Y A k n
  refine ⟨Iff.rfl, trivial, trivial, Iff.rfl, Iff.rfl, fun h => ?_, fun h => ?_⟩
  · exact ⟨h.src, h.tgt, h.grade, h.based, h.left, h.right⟩
  · exact ⟨h.toGood, h.paid⟩
