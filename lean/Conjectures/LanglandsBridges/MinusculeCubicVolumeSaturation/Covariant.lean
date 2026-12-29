import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.CovEval

noncomputable section
open scoped Classical
namespace MCV

/-- Two invertible matrices with the same cubic differ on the right by a stabilizer. -/
private theorem same_cubic {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {c : Cub ℚ} (ht : Testing c) {a b : ℕ} (F : Ten ℚ a b) (hF : Inv wt F) (A B : Mat K)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (he : push A (qCub K c) = push B (qCub K c)) :
    A.det = B.det ∧
      act A (A⁻¹).transpose (qTen K F) = act B (B⁻¹).transpose (qTen K F) := by
  let U := A⁻¹ * B
  have hau : IsUnit A.det := isUnit_iff_ne_zero.mpr ha
  have hu : A * U = B := by
    rw [show U = A⁻¹ * B from rfl, ← mul_assoc, Matrix.mul_nonsing_inv _ hau, one_mul]
  have hd : A.det * U.det = B.det := by rw [← Matrix.det_mul, hu]
  have hn : U.det ≠ 0 := by
    intro h
    apply hb
    rw [← hd, h, mul_zero]
  have hp : push U (qCub K c) = qCub K c := by
    rw [show U = A⁻¹ * B from rfl, push_mul, ← he, ← push_mul,
      Matrix.nonsing_inv_mul _ hau, push_one]
  obtain ⟨hdet, hact⟩ := ht K U hn hp
  constructor
  · rwa [hdet, mul_one] at hd
  · rw [← hu, Matrix.mul_inv_rev, Matrix.transpose_mul, act_mul, hact a b F hF]

theorem cov_descends {c : Cub ℚ} (ht : Testing c) {a b : ℕ} (F : Ten ℚ a b)
    (hF : Inv wt F) (x : Word a) (y : Word b) (r : ℕ) :
    Descends (R c) (gen.det ^ r * cov F x y) := by
  intro K _ _ _ f g hf hg hfg
  rw [map_gen_det] at hf hg
  have he : push (gen.map f) (qCub K c) = push (gen.map g) (qCub K c) := by
    funext z
    rw [← map_push_gen, ← map_push_gen]
    apply hfg
    exact Algebra.subset_adjoin ⟨z, rfl⟩
  obtain ⟨hd, ha⟩ := same_cubic ht F hF _ _ hf hg he
  rw [map_cov F x y r f hf, map_cov F x y r g hg, hd, ha]

end MCV
