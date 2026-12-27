import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockAffine

open MeasureTheory Finset

namespace P61.Base
noncomputable section

open Blocks

namespace BlockKernel

variable {B : Base} (D : B.BlockKernel)

def prefixWeight (u : List Bool) (a : Bool) (y : ℝ) : ℝ :=
  (B.q ^ u.length)⁻¹ * (D.v (B.start u a y) / D.v (B.prestate a y)) *
    D.path u (B.start u a y)

def response (k j d : ℕ) (i : ℕ × ℤ) (y : ℝ) : ℂ :=
  ∑ b : Bool, Blocks.sign b • (B.lastPhase k j b i *
    D.tail d (B.lastState j b y) (B.mu i * B.α⁻¹ ^ (k+j+2)))

end BlockKernel

def blockWord (u : List Bool) (a : Bool) (j : ℕ) (b : Bool) (t : List Bool) : List Bool :=
  u ++ a :: (List.replicate j true ++ b :: t)

theorem blockWord_length (u : List Bool) (a : Bool) (j : ℕ) (b : Bool) (t : List Bool) :
    (blockWord u a j b t).length = u.length + j + 2 + t.length := by
  simp only [blockWord, List.length_append, List.length_cons, List.length_replicate]
  omega

variable (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (H : ℕ → ℝ → ℝ)

theorem transform_weight (u : List Bool) (a : Bool) (j : ℕ) (b : Bool) (t : List Bool) (y : ℝ) :
    let D := B.alternating v p H
    (B.q ^ (u.length+1))⁻¹ *
      (D.v (B.start u a y) * D.firstLong (blockWord u a j b t) u.length j (B.start u a y)) =
      Blocks.sign a * ((H (j+1) y * D.prefixWeight u a y) *
        (Blocks.sign b * D.F t (B.lastState j b y))) := by
  intro D
  have hs := D.firstLong_split u a (List.replicate j true) b t (B.start u a y)
  rw [List.length_replicate] at hs
  have hx : B.after u (B.start u a y) = B.prestate a y := B.after_before _ _
  have hm : mask (List.replicate j true ++ [b]) = Blocks.sign b := by
    rw [mask_append, ite_eq_left]
    intro z hz
    exact (List.mem_replicate.mp hz).2
  rw [blockWord, hs, hx, advance_prestate, BlockKernel.prefixWeight, lastState]
  simp only [D, alternating, hm, List.length_append, List.length_replicate,
    List.length_singleton, advance_prestate, pow_succ, mul_inv, div_eq_mul_inv]
  have hq := B.q_pos
  field_simp

theorem transform_piece (u : List Bool) (a : Bool) (j : ℕ) (b : Bool) {d : ℕ} (t : Word d)
    (i : ℕ × ℤ) (y : ℝ) :
    let D := B.alternating v p H
    (B.q ^ (u.length+1))⁻¹ • D.piece u.length j i (blockWord u a j b (List.ofFn t))
      (B.start u a y) =
    Blocks.sign a • (B.prefixPhase u a j i *
      ((H (j+1) y * D.prefixWeight u a y) •
        ((Blocks.sign b • (B.lastPhase u.length j b i *
          (D.F (List.ofFn t) (B.lastState j b y) •
            e (B.mu i * B.α⁻¹ ^ (u.length+j+2) * futureN B.α⁻¹ t.read 0 d)))) *
          B.osc u.length i y))) := by
  intro D
  have hs := B.transform_weight v p H u a j b (List.ofFn t) y
  dsimp only at hs
  rw [BlockKernel.piece, smul_smul, hs, blockWord, B.split_phase, futureList_ofFn]
  simp only [D, mul_smul, smul_mul_assoc, mul_smul_comm]

theorem sum_transform_piece (u : List Bool) (a : Bool) (j d : ℕ) (i : ℕ × ℤ) (y : ℝ) :
    let D := B.alternating v p H
    (B.q ^ (u.length+1))⁻¹ • (∑ b : Bool, ∑ t : Word d,
      D.piece u.length j i (blockWord u a j b (List.ofFn t)) (B.start u a y)) =
      Blocks.sign a • (B.prefixPhase u a j i *
        ((H (j+1) y * D.prefixWeight u a y) •
          (D.response u.length j d i y * B.osc u.length i y))) := by
  intro D
  rw [Finset.smul_sum]
  simp only [D, BlockKernel.response, BlockKernel.tail, Finset.smul_sum, Finset.mul_sum,
    Finset.sum_mul, B.transform_piece]

end
end P61.Base
