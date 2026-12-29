import Mathlib

namespace CyclePartitionProof

/-!
A weighted stopping alternative for finite sequences.
The final k layers come first in reverse order. A j is the remaining mass
and u j is its one-step decrement. Error terms and decrements may be signed.
The stopping choice will determine the layer used for folding.
-/

open Finset

namespace PrefixSelection

/-- Either one of the n eligible layers pays all earlier cost and the error,
or the total mass is bounded by discounted terminal data. The price
hypothesis and conclusion are written without division. -/
theorem terminal_or_gap (k n : ℕ) (A u E : ℕ → ℝ) {r a b : ℝ}
    (hr : 1 < r) (ha : 0 ≤ a) (price : r ^ (k+1) * b ≤ a * (r-1))
    (nonneg : ∀ j < k+n, 0 ≤ A j)
    (step : ∀ j < k+n, A j = u j + A (j+1)) (last : A (k+n) = 0) :
    (∃ j < n, b * A j + E j ≤ a * u (k+j)) ∨
    a * A 0 ≤ a * r * (∑ j ∈ range k, r ^ j * u j) +
      r ^ (k+1) * (∑ j ∈ range n, r ^ j * E j) := by
  by_cases h : ∃ j < n, b * A j + E j ≤ a * u (k+j)
  · exact Or.inl h
  right
  have hr0 : 0 ≤ r := (zero_lt_one.trans hr).le
  have fail : a * (∑ j ∈ range n, r ^ j * u (k+j)) ≤
      b * (∑ j ∈ range n, r ^ j * A j) + ∑ j ∈ range n, r ^ j * E j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : a * u (k+j) ≤ b * A j + E j :=
      le_of_not_ge (fun h' => h ⟨j, mem_range.mp hj, h'⟩)
    linarith only [mul_le_mul_of_nonneg_left hj' (pow_nonneg hr0 j)]
  have hA (j : ℕ) (hj : j ∈ range (k+n)) : 0 ≤ r ^ j * A j :=
    mul_nonneg (pow_nonneg hr0 _) (nonneg j (mem_range.mp hj))
  have cost : r ^ (k+1) * b * (∑ j ∈ range n, r ^ j * A j) ≤
      a * (r-1) * (∑ j ∈ range (k+n), r ^ j * A j) := by
    have sub : range n ⊆ range (k+n) := range_mono (by omega)
    apply (mul_le_mul_of_nonneg_right price
      (Finset.sum_nonneg (fun j hj => hA j (sub hj)))).trans
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hA j hj))
      (mul_nonneg ha (sub_nonneg.mpr hr.le))
  have telescope : (r-1) * (∑ j ∈ range (k+n), r ^ j * A j) -
      r * (∑ j ∈ range (k+n), r ^ j * u j) = -A 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have ht := Finset.sum_range_sub (fun j => r ^ j * A j) (k+n)
    simp only [last, mul_zero, pow_zero, one_mul, zero_sub] at ht
    refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro j hj
    rw [step j (mem_range.mp hj), pow_succ]
    ring
  have split : (∑ j ∈ range (k+n), r ^ j * u j) =
      (∑ j ∈ range k, r ^ j * u j) + r ^ k * (∑ j ∈ range n, r ^ j * u (k+j)) := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    simp only [pow_add, mul_assoc]
  have hf := mul_le_mul_of_nonneg_left fail (pow_nonneg hr0 (k+1))
  have ht := congrArg (fun x => a * x) telescope
  have hs := congrArg (fun x => a * r * x) split
  rw [pow_succ] at hf cost ⊢
  linarith only [hf, cost, ht, hs]

/-- A scalar closing estimate for an explicit budget. Here q is the minimum partition
cost and N is the graph order. If there are fewer than 19 layers, pad the
reversed sequence with zeroes and take n = 0. -/
theorem eighty (n : ℕ) (N q : ℝ) (A u : ℕ → ℝ) (hN : 0 ≤ N)
    (nonneg : ∀ j < 19+n, 0 ≤ A j)
    (step : ∀ j < 19+n, A j = u j + A (j+1)) (last : A (19+n) = 0)
    (cap : ∀ j < 19, u j ≤ 1.018 * N)
    (finish : q ≤ (1.09 + 1.018 * 50.6) * N + 1.06 * A 0)
    (gap : ∀ j < n, q ≤ 80*N - 70*u (19+j) + 1.06*A j + 3*(49/64)^j*N) :
    q ≤ 80 * N := by
  let r : ℝ := 41/40
  have hr : 1 < r := by norm_num [r]
  have hprice : r^(19+1) * 1.06 ≤ 70 * (r-1) := by norm_num [r]
  rcases terminal_or_gap 19 n A u (fun j => 3*(49/64)^j*N) hr
      (by norm_num : (0:ℝ) ≤ 70) hprice nonneg step last with ⟨j,hj,pay⟩ | tail
  · linarith only [gap j hj, pay]
  have hcap : (∑ j ∈ range 19, r^j * u j) ≤ (r^19-1)/(r-1) * (1.018 * N) := by
    rw [← geom_sum_eq hr.ne', Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (cap j (mem_range.mp hj)) (pow_nonneg (by linarith) _)
  have hgeom : (∑ j ∈ range n, (r*(49/64))^j) ≤ 5 := by
    rw [geom_sum_eq (by norm_num [r] : r*(49/64) ≠ 1)]
    apply (div_le_iff_of_neg (by norm_num [r])).mpr
    have hp : 0 ≤ (r*(49/64))^n := pow_nonneg (by norm_num [r]) _
    linarith only [hp, show r = 41/40 from rfl]
  have he : (∑ j ∈ range n, r^j * (3*(49/64)^j*N)) ≤ 5 * (3*N) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hgeom (by positivity : 0 ≤ 3*N))
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring)
  have hx := mul_le_mul_of_nonneg_left hcap (by norm_num [r] : 0 ≤ 70*r)
  have hy := mul_le_mul_of_nonneg_left he (by norm_num [r] : 0 ≤ r^(19+1))
  norm_num [r] at hx hy tail
  linarith only [finish, tail, hx, hy, hN]

end PrefixSelection

end CyclePartitionProof
