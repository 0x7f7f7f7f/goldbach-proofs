import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixMatOpsFormulas :
    (∀ (X Y Z T : Conjectures.Bsd.MegaC14C15.Mold) (A : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y) (Bm : Conjectures.Bsd.MegaC14C15.Mold.Mat Y Z) (A' : Conjectures.Bsd.MegaC14C15.Mold.Mat X Z) (B' : Conjectures.Bsd.MegaC14C15.Mold.Mat T Z) (e : (D : ℕ) → Conjectures.Bsd.MegaC14C15.Mold.ix X D ≃ Conjectures.Bsd.MegaC14C15.Mold.ix Y D) (x : ℕ → Conjectures.Bsd.SeedC03.KB) (D : ℕ), Conjectures.Bsd.MegaC14C15.Mold.Mat.comp Bm A D = Bm D * A D ∧ Conjectures.Bsd.MegaC14C15.Mold.Mat.ten A B' D = Matrix.kronecker (A D) (B' D) ∧ Conjectures.Bsd.MegaC14C15.Mold.Mat.pair A A' D = Matrix.fromRows (A D) (A' D) ∧ Conjectures.Bsd.MegaC14C15.Mold.Mat.copair A' B' D = Matrix.fromCols (A' D) (B' D) ∧ Conjectures.Bsd.MegaC14C15.Mold.Mat.perm e D = (Conjectures.Bsd.MegaC14C15.Mold.id X D).submatrix (e D).symm (fun u => u) ∧ Conjectures.Bsd.MegaC14C15.Mold.Mat.rate A D = ((A D).rank : ℝ) / Conjectures.Bsd.MegaC14C15.Budget.dsq D ^ Conjectures.Bsd.MegaC14C15.Mold.grade X ∧ Conjectures.Bsd.MegaC14C15.Mold.fst X Y = Conjectures.Bsd.MegaC14C15.Mold.Mat.copair (Conjectures.Bsd.MegaC14C15.Mold.id X) 0 ∧ Conjectures.Bsd.MegaC14C15.Mold.snd X Y = Conjectures.Bsd.MegaC14C15.Mold.Mat.copair 0 (Conjectures.Bsd.MegaC14C15.Mold.id Y) ∧ Conjectures.Bsd.MegaC14C15.Mold.swap X Y = Conjectures.Bsd.MegaC14C15.Mold.Mat.perm (fun _ => Equiv.prodComm _ _) ∧ Conjectures.Bsd.MegaC14C15.Mold.lunit X = Conjectures.Bsd.MegaC14C15.Mold.Mat.perm (fun _ => Equiv.punitProd _) ∧ Conjectures.Bsd.MegaC14C15.Mold.runit X = Conjectures.Bsd.MegaC14C15.Mold.Mat.perm (fun _ => Equiv.prodPUnit _) ∧ Conjectures.Bsd.MegaC14C15.Mold.assoc X Y Z = Conjectures.Bsd.MegaC14C15.Mold.Mat.perm (fun _ => Equiv.prodAssoc _ _ _) ∧ Conjectures.Bsd.MegaC14C15.Mold.num x D = Matrix.of (fun _ _ => x D)) := by
  intro X Y Z T A Bm A' B' e x D
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
