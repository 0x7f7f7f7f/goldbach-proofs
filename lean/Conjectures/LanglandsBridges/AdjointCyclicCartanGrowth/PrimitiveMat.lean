import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PathCounts

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type}

theorem mat_nonneg (N : A → A → Prop) (S : Finset A) :
    ∀ i j, 0 ≤ matN N S i j := by
  intro i j
  rw [matN, Matrix.of_apply]
  split <;> norm_num

variable [DecidableEq A] {N : A → A → Prop} {S : Finset A}

private theorem concat_pos {d e : ℕ} {i j k : ↥S}
    (h : 0 < (matN N S ^ d) i j) (h' : 0 < (matN N S ^ e) j k) :
    0 < (matN N S ^ (d + e)) i k := by
  rw [pow_add, Matrix.mul_apply]
  refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ j, mul_pos h h'⟩
  exact mul_nonneg (Matrix.pow_apply_nonneg (mat_nonneg N S) d i l)
    (Matrix.pow_apply_nonneg (mat_nonneg N S) e l k)

private theorem connected_pos (hc : connected N S) (i j : ↥S) :
    ∃ d : ℕ, 0 < (matN N S ^ d) i j := by
  have walk (y : A) (hy : y ∈ S) (h : Relation.ReflTransGen (linked N S) i.val y) :
      ∃ d : ℕ, 0 < (matN N S ^ d) i ⟨y, hy⟩ := by
    induction h with
    | refl =>
      refine ⟨0, ?_⟩
      rw [pow_zero, Matrix.one_apply_eq]
      exact zero_lt_one
    | @tail x y _ he ih =>
      obtain ⟨d, hd⟩ := ih he.1
      have hn := he.2.2.2.1
      have hxy : 0 < (matN N S ^ 1) ⟨x, he.1⟩ ⟨y, hy⟩ := by
        rw [pow_one, matN, Matrix.of_apply, ite_eq_right hn]
        exact zero_lt_one
      exact ⟨d + 1, concat_pos hd hxy⟩
  exact walk j.val j.property (hc _ i.property _ j.property)

private theorem loop_pos {r : ↥S} (h : ¬ N r.val r.val) (d : ℕ) :
    0 < (matN N S ^ d) r r := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply concat_pos ih
    rw [pow_one, matN, Matrix.of_apply, ite_eq_right h]
    exact zero_lt_one

variable [Fintype A]

theorem mat_primitive (hg : GrowthData N S) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, 0 < (matN N S ^ d) i j := by
  obtain ⟨a, ha, hloop⟩ := hg.2.2.2.2.2.2.1
  let r : ↥S := ⟨a, ha⟩
  choose d hd using connected_pos hg.2.1
  -- Route every pair through r, then use the loop at r to fill the remaining steps.
  let via (ij : ↥S × ↥S) := d ij.1 r + d r ij.2
  let m := Finset.univ.sup via
  refine ⟨m + 1, Nat.succ_pos _, fun i j => ?_⟩
  have hle : d i r + d r j ≤ m := Finset.le_sup (f := via) (Finset.mem_univ (i, j))
  rw [show m + 1 = d i r + (m + 1 - (d i r + d r j)) + d r j by omega]
  exact concat_pos (concat_pos (hd i r) (loop_pos (r := r) hloop _)) (hd r j)

private theorem weighted_sum {M : Matrix A A ℝ} {R : ℝ} {u : A → ℝ}
    (he : M.mulVec u = R • u) (n : ℕ) :
    ∑ i, ∑ j, (M ^ n) i j * u j = R ^ n * ∑ i, u i := by
  have hp : (M ^ n).mulVec u = R ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  change ∑ i, (M ^ n).mulVec u i = _
  rw [hp, Finset.mul_sum]
  rfl

theorem core_growth (hgr : GrowthData N S) {R : ℝ} (hr : 0 < R)
    {u : ↥S → ℝ} (hu : ∀ i, 0 < u i) (he : (matN N S).mulVec u = R • u) :
    ExpBound R (numN N S) ∧ ∃ c : ℝ, 0 < c ∧ ∀ n, c * R ^ n ≤ (numN N S n : ℝ) := by
  obtain ⟨a, ha, _⟩ := hgr.2.2.2.2.2.2.1
  have hne : (Finset.univ : Finset ↥S).Nonempty := ⟨⟨a, ha⟩, Finset.mem_univ _⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image _ u hne
  obtain ⟨h, _, hh⟩ := Finset.exists_max_image _ u hne
  let U := ∑ i, u i
  have hU : 0 < U := Finset.sum_pos (fun i _ => hu i) hne
  -- An n-step walk is a normal word of length n + 1.
  have hb (n : ℕ) :
      (numN N S (n+1) : ℝ) * u l ≤ R ^ n * U ∧ R ^ n * U ≤ (numN N S (n+1) : ℝ) * u h := by
    unfold U
    rw [numN_eq, ← weighted_sum he n]
    simp only [Finset.sum_mul]
    constructor
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left (hl j hj) (Matrix.pow_apply_nonneg (mat_nonneg N S) n i j)
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left (hh j hj) (Matrix.pow_apply_nonneg (mat_nonneg N S) n i j)
  constructor
  · refine ⟨max 1 (U / (u l * R)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    rintro (_ | n)
    · rw [numN_zero, Nat.cast_one, pow_zero, mul_one]
      exact le_max_left _ _
    · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _))
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (hu l) hr), ← mul_assoc, pow_succ,
        ← mul_assoc U, mul_comm U (R ^ n)]
      exact mul_le_mul_of_nonneg_right (hb n).1 hr.le
  · refine ⟨min 1 (U / (u h * R)), lt_min zero_lt_one (div_pos hU (mul_pos (hu h) hr)), ?_⟩
    rintro (_ | n)
    · rw [numN_zero, Nat.cast_one, pow_zero, mul_one]
      exact min_le_left _ _
    · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hr.le _))
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (hu h) hr), pow_succ,
        ← mul_assoc U, mul_comm U (R ^ n), ← mul_assoc _ (u h)]
      exact mul_le_mul_of_nonneg_right (hb n).2 hr.le

end ACG
