import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common

noncomputable section
open scoped Classical
namespace ACG

variable {I : Type} [Fintype I] [DecidableEq I]

def normMat (M : Matrix I I ℝ) (R : ℝ) (u : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => M i j * u j / (R * u i)

variable (M : Matrix I I ℝ) {R : ℝ} {u : I → ℝ}

theorem normMat_pow (hR : 0 < R) (hu : ∀ i, 0 < u i) (n : ℕ) (i j : I) :
    (normMat M R u ^ n) i j = (M ^ n) i j * u j / (R ^ n * u i) := by
  induction n generalizing i j with
  | zero =>
    by_cases h : i = j
    · subst j
      simp [(hu i).ne']
    · simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih, normMat, Matrix.of_apply]
    field_simp [(hu k).ne', (hu i).ne']

theorem normMat_rows (hR : 0 < R) (hu : ∀ i, 0 < u i) (he : M.mulVec u = R • u)
    (n : ℕ) (i : I) : ∑ j, (normMat M R u ^ n) i j = 1 := by
  have he' : (M ^ n).mulVec u = R ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he, smul_smul, pow_succ]
  simp only [normMat_pow M hR hu, ← Finset.sum_div]
  change (M ^ n).mulVec u i / (R ^ n * u i) = 1
  rw [he', Pi.smul_apply, smul_eq_mul, div_self (mul_pos (pow_pos hR _) (hu i)).ne']

theorem normMat_nonneg (h0 : ∀ i j, 0 ≤ M i j) (hR : 0 < R) (hu : ∀ i, 0 < u i)
    (n : ℕ) (i j : I) : 0 ≤ (normMat M R u ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) ?_
    exact div_nonneg (mul_nonneg (h0 k j) (hu j).le) (mul_pos hR (hu k)).le

theorem normMat_pos {d : ℕ} (hd : ∀ i j, 0 < (M ^ d) i j) (hR : 0 < R)
    (hu : ∀ i, 0 < u i) (i j : I) : 0 < (normMat M R u ^ d) i j := by
  rw [normMat_pow M hR hu]
  exact div_pos (mul_pos (hd i j) (hu j)) (mul_pos (pow_pos hR _) (hu i))

theorem normMat_trace (hR : 0 < R) (hu : ∀ i, 0 < u i) (n : ℕ) :
    Matrix.trace (normMat M R u ^ n) = Matrix.trace (M ^ n) / R ^ n := by
  change (∑ i, (normMat M R u ^ n) i i) = (∑ i, (M ^ n) i i) / R ^ n
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normMat_pow M hR hu, mul_div_mul_right _ _ (hu i).ne']

end ACG
