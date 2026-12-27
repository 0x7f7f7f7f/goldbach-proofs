import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixMoldGradeIxId :
    (∀ (X Y : Conjectures.Bsd.MegaC14C15.Mold) (g : ℕ) (n : ℕ → ℕ) (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) Conjectures.Bsd.SeedC03.KB) (D : ℕ), Conjectures.Bsd.MegaC14C15.Mold.grade (1 : Conjectures.Bsd.MegaC14C15.Mold) = 0 ∧ Conjectures.Bsd.MegaC14C15.Mold.grade Conjectures.Bsd.MegaC14C15.Mold.block = 1 ∧ Conjectures.Bsd.MegaC14C15.Mold.grade (Conjectures.Bsd.MegaC14C15.Mold.atom g n e) = g ∧ Conjectures.Bsd.MegaC14C15.Mold.grade (X + Y) = Conjectures.Bsd.MegaC14C15.Mold.grade X ∧ Conjectures.Bsd.MegaC14C15.Mold.grade (X * Y) = Conjectures.Bsd.MegaC14C15.Mold.grade X + Conjectures.Bsd.MegaC14C15.Mold.grade Y ∧ Conjectures.Bsd.MegaC14C15.Mold.ix (1 : Conjectures.Bsd.MegaC14C15.Mold) D = Unit ∧ Conjectures.Bsd.MegaC14C15.Mold.ix Conjectures.Bsd.MegaC14C15.Mold.block D = Fin (D ^ 2) ∧ Conjectures.Bsd.MegaC14C15.Mold.ix (Conjectures.Bsd.MegaC14C15.Mold.atom g n e) D = Fin (n D) ∧ Conjectures.Bsd.MegaC14C15.Mold.ix (X + Y) D = (Conjectures.Bsd.MegaC14C15.Mold.ix X D ⊕ Conjectures.Bsd.MegaC14C15.Mold.ix Y D) ∧ Conjectures.Bsd.MegaC14C15.Mold.ix (X * Y) D = (Conjectures.Bsd.MegaC14C15.Mold.ix X D × Conjectures.Bsd.MegaC14C15.Mold.ix Y D) ∧ Conjectures.Bsd.MegaC14C15.Mold.id (1 : Conjectures.Bsd.MegaC14C15.Mold) D = 1 ∧ Conjectures.Bsd.MegaC14C15.Mold.id Conjectures.Bsd.MegaC14C15.Mold.block D = 1 ∧ Conjectures.Bsd.MegaC14C15.Mold.id (Conjectures.Bsd.MegaC14C15.Mold.atom g n e) = e ∧ Conjectures.Bsd.MegaC14C15.Mold.id (X + Y) D = Matrix.fromBlocks (Conjectures.Bsd.MegaC14C15.Mold.id X D) 0 0 (Conjectures.Bsd.MegaC14C15.Mold.id Y D) ∧ Conjectures.Bsd.MegaC14C15.Mold.id (X * Y) D = Matrix.kronecker (Conjectures.Bsd.MegaC14C15.Mold.id X D) (Conjectures.Bsd.MegaC14C15.Mold.id Y D)) := by
  intro X Y g n e D
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
