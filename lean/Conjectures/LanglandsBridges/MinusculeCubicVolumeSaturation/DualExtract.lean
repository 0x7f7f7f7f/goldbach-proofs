import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Block

noncomputable section
open scoped Classical
open Matrix
namespace MCV

def splitCov (n : ℕ) (z : Slots (n+1) → ℚ) (c : Cub ℚ) : Cub ℚ :=
  fun w => ∑ x : Slots n, z (Fin.cons w x) * tower n c x

variable {n h : ℕ} {z : Slots (n+1) → ℚ} {c : Cub ℚ}

private theorem sum_slots (f : Slots (n+1) → ℚ) :
    (∑ y, f y) = ∑ w : Word 3, ∑ x : Slots n, f (Fin.cons w x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Word 3)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

private theorem tower_head (c : Cub ℚ) (w : Word 3) (x : Slots n) :
    tower (n+1) c (Fin.cons w x) = c w * tower n c x := by
  simp only [tower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem block_head (A : Mat ℚ) (v w : Word 3) (y x : Slots n) :
    block (n+1) A (Fin.cons v y) (Fin.cons w x) =
      liftMat A.transpose w v * block n A y x := by
  simp only [block, of_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

private theorem split_pairing (z : Slots (n+1) → ℚ) (c : Cub ℚ) :
    z ⬝ᵥ tower (n+1) c = splitCov n z c ⬝ᵥ c := by
  rw [dotProduct, sum_slots, dotProduct]
  simp only [tower_head, splitCov, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
  ac_rfl

theorem split_nonzero (hz : z ⬝ᵥ tower (n+1) c = 1) : splitCov n z c ≠ 0 := by
  intro he
  rw [split_pairing, he, zero_dotProduct] at hz
  exact zero_ne_one hz

theorem split_mem (n : ℕ) (z : Slots (n+1) → ℚ) (c : Cub ℚ) (w : Word 3) :
    (fun A => splitCov n z (push A c) w) ∈ cubicAlg c := by
  let f : Word 3 → Func := fun u A => push A c u
  have hf (u : Word 3) : f u ∈ cubicAlg c := Algebra.subset_adjoin ⟨u, rfl⟩
  have he : (fun A => splitCov n z (push A c) w) =
      ∑ x : Slots n, z (Fin.cons w x) • (∏ i, f (x i)) := by
    funext A
    simp only [splitCov, tower, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, f]
  rw [he]
  apply (cubicAlg c).sum_mem
  intro x _
  exact (cubicAlg c).smul_mem ((cubicAlg c).prod_mem (fun i _ => hf (x i))) _

private theorem split_transpose (z : Slots (n+1) → ℚ) (c : Cub ℚ) (A : Mat ℚ) :
    push A.transpose (splitCov n z (push A c)) =
      splitCov n ((block (n+1) A).transpose *ᵥ z) c := by
  funext w
  rw [push]
  simp only [splitCov, ← block_mul_tower, mulVec, dotProduct, transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm, sum_slots]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => ?_
  rw [block_head]
  ac_rfl

theorem split_eq (c : Cub ℚ) (A : Mat ℚ)
    (hz : (block (n+1) A).transpose *ᵥ z = A.det ^ h • z) :
    push A.transpose (splitCov n z (push A c)) = A.det ^ h • splitCov n z c := by
  rw [split_transpose, hz]
  funext w
  simp only [splitCov, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end MCV
