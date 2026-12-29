import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Normalized

noncomputable section
open scoped Classical
open Filter
namespace ACG

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

-- Each row assigns weight at least δ to a minimizing entry of the column.
private theorem col_contract (Q A : Matrix I I ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hQ : ∀ i j, δ ≤ Q i j) (hs : ∀ i, ∑ j, Q i j = 1) (hε : 0 ≤ ε)
    (hA : ∀ i j k, A i k - A j k ≤ ε) (i j k : I) :
    (Q * A) i k - (Q * A) j k ≤ (1 - δ) * ε := by
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ (fun l => A l k) Finset.univ_nonempty
  have hlo : A m k ≤ (Q * A) j k := by
    calc
      A m k = ∑ l, Q j l * A m k := by rw [← Finset.sum_mul, hs j, one_mul]
      _ ≤ (Q * A) j k := by
        rw [Matrix.mul_apply]
        exact Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hm l hl) (hδ.trans (hQ j l))
  have hhi : (Q * A) i k ≤ A m k + ε - δ * ε := by
    calc
      (Q * A) i k ≤ ∑ l, (Q i l * (A m k + ε) - if l = m then δ * ε else 0) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases h : l = m
        · subst l
          rw [ite_eq_left rfl, mul_add]
          linarith only [mul_le_mul_of_nonneg_right (hQ i m) hε]
        · rw [ite_eq_right h, sub_zero]
          exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (hA l m k))
            (hδ.trans (hQ i l))
      _ = A m k + ε - δ * ε := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs i, one_mul]
        simp
  linarith only [hhi, hlo]

omit [DecidableEq I] [Nonempty I] in
private theorem row_entry_bound (P : Matrix I I ℝ) (h0 : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (i j : I) : P i j ≤ 1 :=
  (Finset.single_le_sum (fun l _ => h0 i l) (Finset.mem_univ j)).trans_eq (hs i)

private theorem col_decay (P : Matrix I I ℝ) (h0 : ∀ n : ℕ, ∀ i j, 0 ≤ (P ^ n) i j)
    (hs : ∀ n : ℕ, ∀ i, ∑ j, (P ^ n) i j = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {d : ℕ} (hq : ∀ i j, δ ≤ (P ^ d) i j)
    (m n : ℕ) (hn : m * d ≤ n) (i j k : I) : (P ^ n) i k - (P ^ n) j k ≤ (1 - δ) ^ m := by
  induction m generalizing n i j k with
  | zero =>
    rw [pow_zero]
    exact (sub_le_self _ (h0 n j k)).trans (row_entry_bound (P ^ n) (h0 n) (hs n) i k)
  | succ m ih =>
    rw [Nat.succ_mul] at hn
    have hdecomp : P ^ n = P ^ d * P ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_of_le (show d ≤ n by omega)]
    rw [hdecomp, pow_succ']
    exact col_contract _ _ hδ hq (hs d) (pow_nonneg (sub_nonneg.mpr hδ') _)
      (ih (n - d) (by omega)) i j k

private theorem stochastic_trace_limit (P : Matrix I I ℝ)
    (h0 : ∀ n : ℕ, ∀ i j, 0 ≤ (P ^ n) i j)
    (hs : ∀ n : ℕ, ∀ i, ∑ j, (P ^ n) i j = 1) {d : ℕ}
    (hp : ∀ i j, 0 < (P ^ d) i j) :
    Tendsto (fun n : ℕ => Matrix.trace (P ^ n)) atTop (nhds 1) := by
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ
    (fun x : I × I => (P ^ d) x.1 x.2) Finset.univ_nonempty
  let δ := (P ^ d) z.1 z.2
  have hδ : 0 < δ := hp _ _
  have hδ' : δ ≤ 1 := row_entry_bound _ (h0 d) (hs d) _ _
  have hq : ∀ i j, δ ≤ (P ^ d) i j := fun i j => hz (i, j) (Finset.mem_univ _)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ')
    (sub_lt_self (1 : ℝ) hδ)
  have hdiff (i : I) : Tendsto (fun n : ℕ => (P ^ n) i i - (P ^ n) z.1 i) atTop (nhds 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    refine ⟨m * d, fun n hn => ?_⟩
    have hb := col_decay P h0 hs hδ.le hδ' hq m n hn
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨hb i z.1 i, hb z.1 i i⟩) hm
  have hsum := tendsto_finsetSum (f := fun i (n : ℕ) => (P ^ n) i i - (P ^ n) z.1 i)
    (a := fun _ => 0) Finset.univ (fun i _ => hdiff i)
  simpa only [Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib, hs, sub_add_cancel,
    Finset.sum_const_zero, zero_add] using hsum.add_const 1

theorem trace_limit (M : Matrix I I ℝ) (h0 : ∀ i j, 0 ≤ M i j)
    (hp : ∃ d : ℕ, 0 < d ∧ ∀ i j, 0 < (M ^ d) i j)
    {R : ℝ} (hR : 0 < R) {u : I → ℝ} (hu : ∀ i, 0 < u i) (he : M.mulVec u = R • u) :
    Tendsto (fun n : ℕ => Matrix.trace (M ^ n) / R ^ n) atTop (nhds 1) := by
  obtain ⟨d, _, hd⟩ := hp
  have h := stochastic_trace_limit (normMat M R u) (normMat_nonneg M h0 hR hu)
    (normMat_rows M hR hu he) (normMat_pos M hd hR hu)
  simpa only [normMat_trace M hR hu] using h

end ACG
