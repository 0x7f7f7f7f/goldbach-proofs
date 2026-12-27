import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixMatCompRankBounds : (∀ (X Y Z : Conjectures.Bsd.MegaC14C15.Mold) (A : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y) (Bm : Conjectures.Bsd.MegaC14C15.Mold.Mat Y Z) (D : ℕ), ((Conjectures.Bsd.MegaC14C15.Mold.Mat.comp Bm A) D).rank ≤ (A D).rank ∧ ((Conjectures.Bsd.MegaC14C15.Mold.Mat.comp Bm A) D).rank ≤ (Bm D).rank ∧ (((Conjectures.Bsd.MegaC14C15.Mold.Mat.comp Bm A) D).rank : ℝ) ≤ ((A D).rank : ℝ)) := by
  intro X Y Z A Bm D
  have h := Matrix.rank_mul_le_right (Bm D) (A D)
  exact ⟨h, Matrix.rank_mul_le_left (Bm D) (A D), Nat.cast_le.mpr h⟩
