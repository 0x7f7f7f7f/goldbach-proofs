import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common

noncomputable section
open scoped Classical Matrix
namespace ACG

variable {I : Type} [Fintype I]

namespace Perron

-- For a nonnegative vector of sum one, the sum of all entries bounds every feasible rate.
private def candidates (M : Matrix I I ℝ) : Set (ℝ × (I → ℝ)) :=
  (Set.Icc 40 (∑ i, ∑ j, M i j) ×ˢ Set.Icc 0 1) ∩
    {z | ∑ i, z.2 i = 1} ∩ {z | ∀ i, z.1 * z.2 i ≤ M.mulVec z.2 i}

private theorem compact_candidates (M : Matrix I I ℝ) : IsCompact (candidates M) := by
  apply IsCompact.inter_right
  · apply IsCompact.inter_right (isCompact_Icc.prod isCompact_Icc)
    exact isClosed_eq (by fun_prop) continuous_const
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le (by fun_prop) ?_
    exact (continuous_apply i).comp (continuous_const.matrix_mulVec continuous_snd)

private theorem has_candidate (M : Matrix I I ℝ) (h0 : ∀ i j, 0 ≤ M i j)
    {r : ℝ} (hr : 40 ≤ r) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (hne : v ≠ 0)
    (h : ∀ i, r * v i ≤ M.mulVec v i) : ∃ w, (r, w) ∈ candidates M := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hs : 0 < ∑ i, v i := Finset.sum_pos' (fun i _ => hv i)
    ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hv j) (Ne.symm hj)⟩
  let c := (∑ i, v i)⁻¹
  let w := c • v
  have hc : 0 < c := inv_pos.mpr hs
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg hc.le (hv i)
  have hsum : ∑ i, w i = 1 := by
    simp only [w, c, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  have hw1 (i : I) : w i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans_eq hsum
  have ht (i : I) : r * w i ≤ M.mulVec w i := by
    simp only [w, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm r c]
    exact mul_le_mul_of_nonneg_left (h i) hc.le
  refine ⟨w, ⟨⟨⟨hr, ?_⟩, hw, hw1⟩, hsum⟩, ht⟩
  calc
    r = ∑ i, r * w i := by rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i, M.mulVec w i := Finset.sum_le_sum fun i _ => ht i
    _ ≤ ∑ i, ∑ j, M i j := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_of_le_one_right (h0 i j) (hw1 j)

private theorem positive_mulVec (P : Matrix I I ℝ) (hp : ∀ i j, 0 < P i j)
    {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (hne : v ≠ 0) (i : I) : 0 < P.mulVec v i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp i k).le (hv k))
    ⟨j, Finset.mem_univ j, mul_pos (hp i j) (lt_of_le_of_ne (hv j) (Ne.symm hj))⟩

private theorem improve [Nonempty I] (M : Matrix I I ℝ) {R : ℝ} {u : I → ℝ}
    (hu : ∀ i, 0 < u i) (ht : ∀ i, R * u i < M.mulVec u i) :
    ∃ r : ℝ, R < r ∧ ∀ i, r * u i ≤ M.mulVec u i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => M.mulVec u i / u i) Finset.univ_nonempty
  exact ⟨M.mulVec u j / u j, (lt_div_iff₀ (hu j)).mpr (ht j),
    fun i => (le_div_iff₀ (hu i)).mp (hj i (Finset.mem_univ i))⟩

end Perron

open Perron

theorem perron40 [DecidableEq I] (M : Matrix I I ℝ) (h0 : ∀ i j, 0 ≤ M i j)
    (hp : ∃ d : ℕ, 0 < d ∧ ∀ i j, 0 < (M ^ d) i j)
    (hw : ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ ∀ i, 40 * v i ≤ M.mulVec v i) :
    ∃ R : ℝ, 40 ≤ R ∧ ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ M.mulVec u = R • u := by
  obtain ⟨w, hw0, hwne, hw⟩ := hw
  obtain ⟨i, _⟩ := Function.ne_iff.mp hwne
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨x, hx⟩ := has_candidate M h0 le_rfl hw0 hwne hw
  obtain ⟨⟨R, v⟩, ⟨⟨⟨⟨hR, _⟩, hv, _⟩, hs⟩, ht⟩, hmax⟩ :=
    (compact_candidates M).exists_isMaxOn ⟨(40, x), hx⟩ continuous_fst.continuousOn
  change 40 ≤ R at hR
  change ∀ i, R * v i ≤ M.mulVec v i at ht
  have hvne : v ≠ 0 := by
    change ∑ i, v i = 1 at hs
    intro he
    simp [he] at hs
  obtain ⟨d, _, hd⟩ := hp
  let u := (M ^ d).mulVec v
  have hu : ∀ i, 0 < u i := positive_mulVec (M ^ d) hd hv hvne
  refine ⟨R, hR, u, hu, ?_⟩
  -- A nonzero nonnegative difference becomes strictly positive in every coordinate.
  have he : (M ^ d).mulVec (M.mulVec v - R • v) = M.mulVec u - R • u := by
    unfold u
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← pow_succ, ← pow_succ']
  by_cases hz : M.mulVec v - R • v = 0
  · apply sub_eq_zero.mp
    rw [← he, hz, Matrix.mulVec_zero]
  have hs' : ∀ i, 0 ≤ (M.mulVec v - R • v) i := fun i => sub_nonneg.mpr (ht i)
  have ht' : ∀ i, R * u i < M.mulVec u i := by
    intro i
    have h := positive_mulVec (M ^ d) hd hs' hz i
    rw [he] at h
    exact sub_pos.mp h
  obtain ⟨r, hr, hr'⟩ := improve M hu ht'
  have hune : u ≠ 0 := fun h => (hu i).ne' (congrFun h i)
  obtain ⟨y, hy⟩ := has_candidate M h0 (hR.trans hr.le) (fun i => (hu i).le) hune hr'
  exact (hr.not_ge (hmax hy)).elim

end ACG
