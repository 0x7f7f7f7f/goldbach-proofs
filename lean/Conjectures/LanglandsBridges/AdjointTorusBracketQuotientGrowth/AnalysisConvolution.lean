import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.AnalysisBounds

/-! The logarithmic recurrence transfers every strictly larger geometric bound.
The coefficients of the logarithmic derivative need not be nonnegative. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace ATQ.Series

theorem split_power {U V : ℝ} (hu : 0 < U) (hv : U < V)
    {k n : ℕ} (hk : k < n) :
    U ^ (k+1) * V ^ (n-1-k) ≤ (U/V) ^ k * V ^ n := by
  have h := hu.trans hv
  calc
    _ = U ^ k * U * V ^ (n-1-k) := by rw [pow_succ]
    _ ≤ U ^ k * V * V ^ (n-1-k) := by gcongr
    _ = (U/V) ^ k * V ^ n := by
      rw [mul_assoc, ← pow_succ', show n-1-k+1 = n-k by omega, div_pow,
        div_mul_eq_mul_div, eq_div_iff (pow_pos h _).ne', mul_assoc, ← pow_add,
        Nat.sub_add_cancel hk.le]

theorem recurrence_bound {U V F : ℝ} (hu : 0 < U) (hv : U < V) (hf : 0 < F)
    {m w : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n)
    (hw : ∀ k : ℕ, w k ≤ F * U ^ (k+1))
    (hc : ∀ n, ∑ k ∈ Finset.range n, w k * m (n-1-k) = (n:ℝ) * m n) :
    ∃ E : ℝ, 0 < E ∧ ∀ n, m n ≤ E * V ^ n := by
  have hV := hu.trans hv
  have hq : 0 < U / V := div_pos hu hV
  have hsum := summable_geometric_of_lt_one hq.le ((div_lt_one hV).mpr hv)
  obtain ⟨N,hN⟩ := exists_nat_gt (F * ∑' k : ℕ, (U / V) ^ k)
  obtain ⟨E,hE,hprefix⟩ := finite_bound m hV (N+1)
  have he := zero_lt_one.trans_le hE
  refine ⟨E,he,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n (N+1) with hn | hn
    · exact hprefix n hn
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← hc]
    calc
      _ ≤ ∑ k ∈ Finset.range n, F * (U/V)^k * (E * V^n) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn := Finset.mem_range.mp hk
        refine (mul_le_mul (hw k) (ih (n-1-k) (by omega)) (hm _) (by positivity)).trans ?_
        have hz := mul_le_mul_of_nonneg_left (split_power hu hv hkn)
          (show 0 ≤ F * E by positivity)
        convert hz using 1 <;> ring
      _ ≤ (n:ℝ) * (E * V^n) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ (fun _ _ => (pow_pos hq _).le)) hf.le).trans
          (hN.le.trans (Nat.cast_le.mpr (by omega)))

theorem recurrence_sum {U r F : ℝ} (hu : 0 < U) (hr : U < r) (hf : 0 < F)
    {m w : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n)
    (hw : ∀ k : ℕ, w k ≤ F * U ^ (k+1))
    (hc : ∀ n, ∑ k ∈ Finset.range n, w k * m (n-1-k) = (n:ℝ) * m n) :
    Summable (fun n => m n * r⁻¹ ^ n) := by
  obtain ⟨V,hv,hvr⟩ := exists_between hr
  have hp := hu.trans hv
  have hrp := hu.trans hr
  obtain ⟨E,he,hE⟩ := recurrence_bound hu hv hf hm hw hc
  have hs := summable_geometric_of_lt_one (div_pos hp hrp).le ((div_lt_one hrp).mpr hvr)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hm n) (by positivity)) ?_ (hs.mul_left E)
  intro n
  rw [div_eq_mul_inv, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hE n) (by positivity)

end ATQ.Series
