import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockLaws
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.MixDensity

open MeasureTheory Finset

namespace P61
noncomputable section

theorem Word.read_snoc_last {n : ℕ} (w : Word n) (a : Bool) :
    (w.snoc a).read n = a := by
  rw [Word.read, dite_eq_left (Nat.lt_succ_self n)]
  exact Fin.snoc_last (α := fun _ => Bool) a w

theorem Word.futureN_snoc {n : ℕ} (w : Word n) (a : Bool) (r : ℝ) :
    futureN r (w.snoc a).read 0 (n+1) = futureN r w.read 0 n + (1-r) * bit a * r ^ n := by
  have hf := futureN_on_word r (w.snoc a).read w.read 0 n 0 n
    (fun i hi => by rw [Nat.zero_add, Word.read_snoc w a i hi]) (by omega)
  unfold futureN at hf ⊢
  rw [sum_range_succ, Nat.zero_add, Word.read_snoc_last, mul_add, ← mul_assoc, hf]

namespace Base

theorem futureN_mem (B : Base) (u : ℕ → Bool) (t l : ℕ) :
    futureN B.α⁻¹ u t l ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr B.r_lt_one.le) (sum_nonneg fun _ _ =>
      mul_nonneg (bit_nonneg _) (pow_nonneg B.r_pos.le _))
  · refine le_trans ?_ (future_mem u B.r_pos.le B.r_lt_one t).2
    rw [future_split u B.r_pos.le B.r_lt_one t l]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg B.r_pos.le _)
      (future_mem u B.r_pos.le B.r_lt_one _).1)

namespace BlockKernel

variable {B : Base} (D : B.BlockKernel)

def tail (l : ℕ) (x μ : ℝ) : ℂ :=
  ∑ w : Word l, D.F (List.ofFn w) x • e (μ * futureN B.α⁻¹ w.read 0 l)

variable {D} {ω : ℕ → ℝ}

theorem coeff_eq_integral_tail (r : D.Regular) (h : D.Deletes) (c : D.Controlled ω)
    (l : ℕ) (i : ℕ × ℤ) :
    B.coeff D.density l i =
      ∫ x, D.v x • (e (B.lam i * x) * D.tail l x (B.mu i)) := by
  unfold coeff avg
  rw [← integral_finsetSum _ (fun w _ => B.integrable_phase w.read 0 l (B.lam i) (B.mu i)
    (integrable_density r h c w))]
  simp only [tail, Finset.mul_sum, Finset.smul_sum, phase, state, e_add, density, mul_smul,
    mul_smul_comm]

theorem tail_zero (D : B.BlockKernel) (x μ : ℝ) : D.tail 0 x μ = 1 := by
  rw [tail, Fintype.sum_unique, List.ofFn_zero, F]
  simp [futureN, e]

theorem Deletes.tail_step (h : D.Deletes) (l : ℕ) (x μ : ℝ) :
    D.tail (l + 1) x μ - D.tail l x μ =
      ∑ w : Word l, D.F (List.ofFn w ++ [true]) x •
        (e (μ * futureN B.α⁻¹ w.read 0 l) * (e (μ * ((1 - B.α⁻¹) * B.α⁻¹ ^ l)) - 1)) := by
  unfold tail
  rw [Word.sum_snoc, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  have he (a : Bool) : List.ofFn (w.snoc a) = List.ofFn w ++ [a] := by
    rw [Word.snoc, List.ofFn_succ', List.concat_eq_append]
    simp
  rw [← h.right (List.ofFn w) x]
  simp only [Fintype.sum_bool, he, Word.futureN_snoc, bit, ite_true, Bool.false_eq_true, ite_false,
    mul_one, mul_zero, zero_mul, mul_add, e_add, add_smul, mul_sub, smul_sub,
    show e 0 = 1 by simp [e]]
  abel

theorem norm_tail (h : D.Deletes) (c : D.Controlled ω) (l : ℕ) (x μ : ℝ) :
    ‖D.tail l x μ‖ ≤ 1 := by
  unfold tail
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg (c.nonneg_F _ _), h.sum_F]
  exact le_rfl

theorem norm_tail_sub_one (h : D.Deletes) (c : D.Controlled ω) (l : ℕ) (x μ : ℝ) :
    ‖D.tail l x μ - 1‖ ≤ 2 * Real.pi * |μ| := by
  have he : (1 : ℂ) = ∑ w : Word l, D.F (List.ofFn w) x • e (μ * 0) := by
    rw [← sum_smul, h.sum_F, one_smul, mul_zero]
    simp [e]
  unfold tail
  rw [he, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ w : Word l, D.F (List.ofFn w) x * (2 * Real.pi * |μ|)) (sum_le_sum ?_) ?_)
  · intro w _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (c.nonneg_F _ _)]
    apply mul_le_mul_of_nonneg_left _ (c.nonneg_F _ _)
    refine (e_mul_lipschitz _ _ _).trans ?_
    have hf := B.futureN_mem w.read 0 l
    rw [sub_zero, abs_of_nonneg hf.1]
    exact mul_le_of_le_one_right (by positivity) hf.2
  · rw [← sum_mul, h.sum_F, one_mul]

end BlockKernel
end Base
end
end P61
