import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Feature
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Tensor

noncomputable section
open scoped Classical
open Matrix
namespace MCV

theorem block_one (n : ℕ) : block n 1 = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [block, liftMat_one]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, block, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [liftMat_one, hi])

theorem block_mul (n : ℕ) (A B : Mat ℚ) :
    block n (A * B) = block n A * block n B := by
  ext u v
  simp only [block, Matrix.of_apply, liftMat_mul, Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Word 3)
    (fun i w => liftMat A (u i) w * liftMat B w (v i))]
  simp only [Finset.prod_mul_distrib]

theorem block_trans (n : ℕ) (A : Mat ℚ) :
    block n A.transpose = (block n A).transpose := by
  ext u v
  rfl

def blockAct (n : ℕ) : StarAct (Slots n) where
  ρ := block n
  one := block_one n
  mul := block_mul n
  trans := block_trans n

theorem block_mul_tower (n : ℕ) (A : Mat ℚ) (c : Cub ℚ) :
    block n A *ᵥ tower n c = tower n (push A c) := by
  funext u
  simp only [block, Matrix.mulVec, dotProduct, Matrix.of_apply, tower, push]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Word 3)
    (fun i w => c w * liftMat A (u i) w)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib, mul_comm]

end MCV
