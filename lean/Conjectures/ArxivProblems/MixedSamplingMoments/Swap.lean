import Mathlib

open Finset
namespace MixS

variable {I : Type} [DecidableEq I]

private theorem replace_mem {s : Finset I} {j : ℕ} {i h : I} (hh : h ∈ s)
    {T : Finset I} (ht : T ∈ (s.powersetCard j).filter (fun T => i ∈ T ∧ h ∉ T)) :
    insert h (T.erase i) ∈ (s.powersetCard j).filter (fun T => h ∈ T ∧ i ∉ T) ∧
    insert i ((insert h (T.erase i)).erase h) = T := by
  obtain ⟨ht, hi, hn⟩ := mem_filter.mp ht
  obtain ⟨hs, hj⟩ := mem_powersetCard.mp ht
  have he : h ∉ T.erase i := fun e => hn (mem_of_mem_erase e)
  have hne : i ≠ h := fun e => hn (e ▸ hi)
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self .., ?_⟩, ?_⟩
  · exact insert_subset hh ((erase_subset _ _).trans hs)
  · rw [card_insert_of_notMem he, card_erase_add_one hi, hj]
  · simp [hne]
  · rw [erase_insert he, insert_erase hi]

private theorem exchange {s : Finset I} {j : ℕ} (x : I → ℝ) {i h : I}
    (hi : i ∈ s) (hh : h ∈ s) :
    x h * (∑ T ∈ s.powersetCard j with i ∈ T ∧ h ∉ T, ∏ k ∈ T, x k) =
    x i * (∑ T ∈ s.powersetCard j with h ∈ T ∧ i ∉ T, ∏ k ∈ T, x k) := by
  rw [mul_sum, mul_sum]
  refine sum_bij' (fun T _ => insert h (T.erase i)) (fun T _ => insert i (T.erase h))
    (fun _ ht => (replace_mem hh ht).1) (fun _ ht => (replace_mem hi ht).1)
    (fun _ ht => (replace_mem hh ht).2) (fun _ ht => (replace_mem hi ht).2) ?_
  intro T ht
  obtain ⟨_, hiT, hn⟩ := mem_filter.mp ht
  rw [prod_insert (show h ∉ T.erase i from fun e => hn (mem_of_mem_erase e)),
    ← prod_erase_mul T x hiT]
  ring

private theorem marginal (s : Finset I) (x : I → ℝ) (j : ℕ) (f : I → ℝ) :
    (∑ i ∈ s, f i * (∑ T ∈ s.powersetCard j with i ∈ T, ∏ k ∈ T, x k)) =
    ∑ T ∈ s.powersetCard j, (∏ k ∈ T, x k) * (∑ i ∈ T, f i) := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  rw [sum_ite_mem, inter_eq_right.mpr (mem_powersetCard.mp ht).1]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem swap {I : Type} (s : Finset I) (x : I → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (j : ℕ) :
    (∑ i ∈ s, x i) * (∑ T ∈ s.powersetCard j, (∏ i ∈ T, x i) * (∑ i ∈ T, x i)) ≤
    (∑ i ∈ s, (x i)^2) * (j * ∑ T ∈ s.powersetCard j, ∏ i ∈ T, x i)
    := by
  classical
  let m := fun i => ∑ T ∈ s.powersetCard j with i ∈ T, ∏ k ∈ T, x k
  have split (i h : I) :
      (∑ T ∈ s.powersetCard j with i ∈ T ∧ h ∉ T, ∏ k ∈ T, x k) =
      m i - ∑ T ∈ s.powersetCard j with i ∈ T ∧ h ∈ T, ∏ k ∈ T, x k := by
    simp only [m, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases hi : i ∈ T <;> by_cases hh : h ∈ T <;> simp [hi, hh]
  have pair (i : I) (hi : i ∈ s) (h : I) (hh : h ∈ s) :
      0 ≤ (x h ^ 2 * m i - x h * (x i * m i)) +
        (x i ^ 2 * m h - x i * (x h * m h)) := by
    let c := ∑ T ∈ s.powersetCard j with i ∈ T ∧ h ∈ T, ∏ k ∈ T, x k
    have hc : 0 ≤ c := sum_nonneg fun T ht => prod_nonneg fun k hk =>
      hx k ((mem_powersetCard.mp (mem_filter.mp ht).1).1 hk)
    have he := exchange (j := j) x hi hh
    rw [split i h, split h i] at he
    have hf : (s.powersetCard j).filter (fun T => h ∈ T ∧ i ∈ T) =
        (s.powersetCard j).filter (fun T => i ∈ T ∧ h ∈ T) := by
      ext T
      simp only [mem_filter, and_comm]
    rw [hf] at he
    change x h * (m i - c) = x i * (m h - c) at he
    convert mul_nonneg (sq_nonneg (x h - x i)) hc using 1
    linear_combination (x h - x i) * he
  have hsum := sum_nonneg (s := s) fun i hi => sum_nonneg (s := s) (pair i hi)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum] at hsum
  have hmass : (∑ i ∈ s, m i) = j * ∑ T ∈ s.powersetCard j, ∏ k ∈ T, x k := by
    have he := marginal s x j (fun _ => 1)
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at he
    rw [show (∑ i ∈ s, m i) = _ from he, mul_sum]
    refine sum_congr rfl fun T ht => ?_
    rw [(mem_powersetCard.mp ht).2, mul_comm]
  rw [← marginal s x j x, ← hmass]
  change (∑ i ∈ s, x i) * (∑ i ∈ s, x i * m i) ≤ (∑ i ∈ s, x i ^ 2) * ∑ i ∈ s, m i
  linarith only [hsum]

end MixS
