import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.BoostStochastic

/-!
Choose the sign of the tilt to give nonnegative drift.  A coboundary makes
the conditional mean independent of the current vertex.  The two-cycle of
nonzero weight then forces strict improvement in at least one row.
-/
noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ.Boost

def y (i : Node) : ℝ := (wtL i.val 0 : ℝ)

def edge (b : Node → ℝ) (i j : Node) := y j + b j - b i

def tilted (s : ℝ) : Matrix Node Node ℝ :=
  Matrix.of fun i j => graph i j * Real.exp (s * y j)

theorem tilted_nn (s : ℝ) (i j : Node) : 0 ≤ tilted s i j :=
  mul_nonneg (mat_nonneg Std core i j) (Real.exp_pos _).le

theorem cycle (b : Node → ℝ) :
    ∃ i j, 0 < flow i j ∧ edge b i j ≠ 0 := by
  let k : Node := ⟨.inl ⟨e 0, rt_e 0⟩, mem_core.mpr (by
    change (ht (e 0)).natAbs ≤ 23
    simp [ht, e])⟩
  let r := toral 1
  have hrk : graph r k = 1 := by simp [graph, matN, r, k, toral, Std, e]
  have hkr : graph k r = 1 := by simp [graph, matN, r, k, toral, Std, e]
  have hy : y k = 1 := by simp [y, k, wtL, e]
  have hr : y r = 0 := by simp [y, r, toral, wtL]
  have hpos (i j : Node) (h : graph i j = 1) : 0 < flow i j := by
    rw [flow, normMat, Matrix.of_apply, h, one_mul]
    exact div_pos (u_pos _) (mul_pos rad_pos (u_pos _))
  by_cases h : edge b r k = 0
  · refine ⟨k, r, hpos _ _ hkr, ?_⟩
    unfold edge at *
    rw [hy] at h
    rw [hr]
    linarith only [h]
  · exact ⟨r, k, hpos _ _ hrk, h⟩

theorem mean_edge :
    ∃ (b : Node → ℝ) (c : ℝ), ∀ i, ∑ j, flow i j * edge b i j = c := by
  let _ : Nonempty Node := ⟨toral 0⟩
  obtain ⟨b,c,h⟩ := stochastic.poisson (flow.mulVec y)
  refine ⟨b,c,fun i => ?_⟩
  simp only [edge, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, stochastic.row, one_mul]
  change flow.mulVec y i + flow.mulVec b i - b i = c
  linarith only [h i]

def candidate (s : ℝ) (b : Node → ℝ) (i : Node) : ℝ := u i * Real.exp (s * b i)

theorem candidate_pos (s : ℝ) (b : Node → ℝ) (i : Node) : 0 < candidate s b i :=
  mul_pos (u_pos _) (Real.exp_pos _)

theorem evolve (s : ℝ) (b : Node → ℝ) (i : Node) :
    (tilted s).mulVec (candidate s b) i =
      R * candidate s b i * ∑ j, flow i j * Real.exp (s * edge b i j) := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : Real.exp (s * b i) * Real.exp (s * edge b i j) =
      Real.exp (s * y j) * Real.exp (s * b j) := by
    rw [← Real.exp_add, ← Real.exp_add, edge]; congr 1; ring
  simp only [tilted, Matrix.of_apply, candidate, flow, normMat]
  field_simp [rad_pos.ne', (u_pos i).ne']
  linear_combination -(graph i j * u j) * he

theorem improve_one (t : ℝ) (ht : 0 < t) :
    ∃ (s : ℝ) (v : Node → ℝ), |s| = t ∧ (∀ i, 0 < v i) ∧
      (∀ i, R * v i ≤ (tilted s).mulVec v i) ∧
      ∃ i, R * v i < (tilted s).mulVec v i := by
  obtain ⟨b,c,hb⟩ := mean_edge
  have hex : ∃ s : ℝ, |s| = t ∧ 0 ≤ s * c := by
    rcases le_total 0 c with hc | hc
    · exact ⟨t, abs_of_pos ht, mul_nonneg ht.le hc⟩
    · exact ⟨-t, by rw [abs_neg, abs_of_pos ht], mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr ht.le) hc⟩
  obtain ⟨s,hs,hsc⟩ := hex
  have hs0 : s ≠ 0 := abs_pos.mp (hs.symm ▸ ht)
  have hn (i : Node) : 1 ≤ ∑ j, flow i j * (s * edge b i j + 1) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, stochastic.row,
      mul_left_comm (flow i _) s, ← Finset.mul_sum, hb]
    linarith only [hsc]
  have he (i j : Node) : flow i j * (s * edge b i j + 1) ≤
      flow i j * Real.exp (s * edge b i j) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (stochastic.nn _ _)
  refine ⟨s,candidate s b,hs,candidate_pos s b,?_,?_⟩
  · intro i
    rw [evolve]
    exact le_mul_of_one_le_right (mul_pos rad_pos (candidate_pos _ _ _)).le
      ((hn i).trans (Finset.sum_le_sum fun j _ => he i j))
  obtain ⟨i,j,hij,he'⟩ := cycle b
  refine ⟨i, ?_⟩
  rw [evolve]
  exact lt_mul_of_one_lt_right (mul_pos rad_pos (candidate_pos _ _ _))
    ((hn i).trans_lt (Finset.sum_lt_sum (fun k _ => he i k)
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero hs0 he')) hij⟩))

end ATQ.Boost
