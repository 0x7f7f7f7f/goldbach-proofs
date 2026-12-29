import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Parameters
import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Profile

namespace CyclePartitionProof

/-! Translation between reverse and forward indices and the cost
of discarding low-volume classes and high-degree vertices. -/

namespace EGThirtySeven.Fold

theorem selected {n i j : ℕ} (V : Type*) (hi : i + j + 8 = depth n) :
    (standard n V i).limit ≤ order j ∧
    (standard n V i).h = expansion j ∧
    (standard n V (i + 7)).limit ≤ (2 : ℝ) ^ sizeExp j ∧
    (standard n V (i + 7)).e = (1 / 2 : ℝ) ^ j ∧
    (standard n V (i + 8)).D = degree j := by
  refine ⟨(profile_limit n i (j + 7) (by omega) V).le, ?_,
    (profile_limit n (i + 7) j (by omega) V).le, ?_, ?_⟩
  · change height (depth n - (i + 1)) = _
    rw [show depth n - (i + 1) = j + 7 by omega, height_tail]
    rfl
  · change (1 / 2 : ℝ) ^ (depth n - (i + 7 + 1)) = _
    rw [show depth n - (i + 7 + 1) = j by omega]
  · change (2 : ℝ) ^ exponent (depth n - (i + 8)) = _
    rw [show depth n - (i + 8) = j by omega]
    rfl

/-- Weighted loss of unassigned vertices per unit order of the selected box.
This accounts both for high degrees and small groups in individual batches. -/
theorem loss {j : ℕ} {y : ℝ} (hy : y ≤ order j) :
    1.016 * degree j / endpoints j +
      minimum j * (1 + 4 * y / batch j) / expansion j ≤
      0.01 * (1 / 2 : ℝ) ^ j := by
  let c := (2 : ℝ) ^ (8 + j)
  have hc : 0 < c := by unfold c; positivity
  have ha : (0 : ℝ) < endpoints j := by exact_mod_cast (endpoint_pos j)
  have hb : (0 : ℝ) < batch j := by unfold batch; positivity
  have hh := expansion_pos j
  have hdeg : c * degree j = endpoints j := by
    unfold c degree endpoints A
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    congr 1
    omega
  have hmin : c * minimum j ≤ expansion j / 4 := by
    have hm := (margins j).1
    unfold D B at hm
    unfold c minimum expansion
    rw [le_div_iff₀ (by norm_num), show (4:ℝ) = 2^2 by norm_num]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul : c * minimum j * (4 * order j) = expansion j * batch j := by
    have he := (basic j).1
    unfold c minimum order expansion batch B
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add 2 (H j)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    congr 1
    omega
  have hterm : c * (minimum j * (1 + 4 * y / batch j) / expansion j) ≤ 1.25 := by
    have haux : c * minimum j * (4 * y) / batch j ≤ expansion j := by
      rw [div_le_iff₀ hb, ← hmul]
      gcongr
    rw [← mul_div_assoc, div_le_iff₀ hh, ← mul_assoc, mul_add, mul_one, ← mul_div_assoc]
    linarith only [hmin, haux]
  have hterm' : c * (1.016 * degree j / endpoints j) = 1.016 := by
    rw [← mul_div_assoc, div_eq_iff ha.ne', mul_left_comm, hdeg]
  have he : 1 ≤ (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by
    rw [← mul_pow]
    exact one_le_pow₀ (by norm_num)
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_add, hterm']
  unfold c at *
  rw [pow_add 2 8] at hterm ⊢
  linarith only [hterm, he]

end EGThirtySeven.Fold

end CyclePartitionProof
