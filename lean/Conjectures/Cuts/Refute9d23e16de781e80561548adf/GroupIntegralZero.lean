import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupIntegral
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.FrequencyBounds

open MeasureTheory Finset

namespace P61.Base
noncomputable section

variable (B : Base)

def firstAmplitude (j : ℕ) (i : ℕ × ℤ) : ℂ :=
  e (-B.lam i * ((1 + B.q) / B.q) / 2 +
      B.mu i * (1 - B.α⁻¹) * ∑ l ∈ range j, B.α⁻¹ ^ (l+1)) *
    (1 - e (B.theta i))

def firstFactor (j : ℕ) (i : ℕ × ℤ) : ℂ :=
  B.firstAmplitude j i * (1 - e (B.mu i * (1 - B.α⁻¹) * B.α⁻¹ ^ (j+1)))

theorem norm_firstAmplitude (j : ℕ) (i : ℕ × ℤ) :
    ‖B.firstAmplitude j i‖ = ‖1 - e (B.theta i)‖ := by
  rw [firstAmplitude, norm_mul, norm_e, one_mul]

theorem firstAmplitude_chord (j : ℕ) {i : ℕ × ℤ} (hi : B.Valid i) :
    1 ≤ 2 * B.mass i * ‖B.firstAmplitude j i‖ := by
  rw [B.norm_firstAmplitude]
  exact B.theta_chord hi

private theorem futureList_ones (r : ℝ) (j : ℕ) :
    futureList r (List.replicate j true) = (1-r) * ∑ l ∈ range j, r ^ l := by
  induction j with
  | zero => simp [futureList]
  | succ j ih =>
    rw [List.replicate_succ', futureList_append, List.length_replicate, ih, sum_range_succ]
    simp only [futureList, bit, ite_true]
    ring

theorem sum_prefixPhase_nil (j : ℕ) (i : ℕ × ℤ) :
    (∑ a : Bool, Blocks.sign a • B.prefixPhase [] a j i) = B.firstAmplitude j i := by
  let C := -B.lam i * ((1 + B.q) / B.q) / 2 +
    B.mu i * (1 - B.α⁻¹) * ∑ l ∈ range j, B.α⁻¹ ^ (l+1)
  have hm (a : Bool) :
      B.prefixPhase [] a j i = e (C + B.theta i * bit a) := by
    rw [prefixPhase, List.nil_append, futureList, futureList_ones, start, before,
      prestate, theta, slope]
    unfold C
    simp only [pow_succ, ← Finset.sum_mul]
    congr 1
    have hq := B.q_pos
    field_simp
    ring
  simp only [Fintype.sum_bool, hm, Blocks.sign, bit, Bool.false_eq_true, ite_true, ite_false,
    neg_smul, one_smul, mul_zero, add_zero, mul_one]
  rw [e_add C, show B.firstAmplitude j i = e C * (1 - e (B.theta i)) by rfl]
  ring

def firstIntegral (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (H : ℕ → ℝ → ℝ)
    (j d : ℕ) (i : ℕ × ℤ) : ℂ :=
  ∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), H (j+1) y •
    (e (-(B.lam i / B.q) * y) * (B.alternating v p H).response 0 j d i y)

theorem BlockKernel.response_error {B : Base} {D : B.BlockKernel} {ω : ℕ → ℝ}
    (h : D.Deletes) (c : D.Controlled ω) (k j d : ℕ) (i : ℕ × ℤ) (y : ℝ) :
    ‖D.response k j d i y -
      (1 - e (B.mu i * (1 - B.α⁻¹) * B.α⁻¹ ^ (k+j+1)))‖ ≤
      4 * Real.pi * |B.mu i| * B.α⁻¹ ^ (k+j+2) := by
  let z := e (B.mu i * (1 - B.α⁻¹) * B.α⁻¹ ^ (k+j+1))
  let ν := B.mu i * B.α⁻¹ ^ (k+j+2)
  let T := fun b => D.tail d (B.lastState j b y) ν
  have hr : D.response k j d i y = T false - z * T true := by
    simp only [BlockKernel.response, Fintype.sum_bool, Blocks.sign, bit, lastPhase,
      Bool.false_eq_true, ite_true, ite_false, neg_smul, one_smul, mul_zero, mul_one,
      show e 0 = 1 by simp [e], one_mul, T, ν, z]
    abel
  rw [hr, show T false - z * T true - (1-z) = (T false - 1) - z * (T true - 1) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, show ‖z‖ = 1 from norm_e _, one_mul]
  have ht (b : Bool) : ‖T b - 1‖ ≤ 2 * Real.pi * |ν| :=
    BlockKernel.norm_tail_sub_one h c d _ ν
  refine (add_le_add (ht false) (ht true)).trans ?_
  rw [show |ν| = |B.mu i| * B.α⁻¹ ^ (k+j+2) by
    unfold ν
    rw [abs_mul, abs_of_pos (pow_pos B.r_pos _)]]
  exact le_of_eq (by ring)

namespace Initial

variable {B} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {H : ℕ → ℝ → ℝ}
  {δ κ : ℝ} {A : ℕ → ℝ}

theorem prefixWeight_nil (h : B.Initial v p δ κ) (H : ℕ → ℝ → ℝ) (a : Bool)
    {y : ℝ} (hy : |y| ≤ 1 / 2) :
    (B.alternating v p H).prefixWeight [] a y = 1 := by
  have hb := B.enter_bound a (B.prestate a y) (by rw [B.advance_prestate]; exact hy)
  have hv := h.δpos.trans_le (h.v_lower _ hb)
  simp only [BlockKernel.prefixWeight, start, before, BlockKernel.path, alternating,
    List.length_nil, pow_zero, inv_one, mul_one, div_self hv.ne']

theorem groupIntegral_zero (h : B.Initial v p δ κ) (H : ℕ → ℝ → ℝ)
    (j d : ℕ) (i : ℕ × ℤ) :
    B.groupIntegral v p H 0 j d i = B.firstAmplitude j i * B.firstIntegral v p H j d i := by
  have he (u : Word 0) (a : Bool) :
      (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2),
        B.groupIntegrand v p H u a j d i y) = B.firstIntegral v p H j d i := by
    unfold firstIntegral
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have ho : B.osc 0 i y = e (-(B.lam i / B.q) * y) := by
      simp only [osc, zero_add, pow_one, inv_neg, div_eq_mul_inv, mul_neg]
    simp only [groupIntegrand, List.ofFn_zero, h.prefixWeight_nil H a (abs_le.mpr hy), mul_one, ho]
    rw [mul_comm]
  rw [groupIntegral, Fintype.sum_unique, ← B.sum_prefixPhase_nil, Finset.sum_mul]
  exact sum_congr rfl fun a _ => by rw [he, List.ofFn_zero, smul_mul_assoc]

theorem expansion_zero (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (L : ℕ) (i : ℕ × ℤ) :
    B.blockCoeff v p H L i - B.blockCoeff v p 0 L i =
      (∑ j ∈ range (L-1), B.firstAmplitude j i * B.firstIntegral v p H j (L-(j+2)) i) +
      ∑ k ∈ range (L-1), ∑ j ∈ range (L-(k+2)),
        B.groupIntegral v p H (k+1) j (L-(k+1+j+2)) i := by
  rw [h.expansion_integral s]
  cases L with
  | zero => simp
  | succ L =>
    rw [sum_range_succ', add_comm]
    simp only [Nat.zero_add, Nat.add_sub_cancel, h.groupIntegral_zero]

theorem firstFactor_error (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (j d : ℕ) (i : ℕ × ℤ) (y : ℝ) :
    ‖B.firstAmplitude j i * (B.alternating v p H).response 0 j d i y -
      B.firstFactor j i‖ ≤
      ‖B.firstAmplitude j i‖ * (4 * Real.pi * |B.mu i| * B.α⁻¹ ^ (j+2)) := by
  rw [firstFactor, ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have c := s.correction B h.δpos h.κpos
  simpa only [Nat.zero_add] using
    BlockKernel.response_error (h.deletes c) (h.controlled c) 0 j d i y

end Initial
end
end P61.Base
