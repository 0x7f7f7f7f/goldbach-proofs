import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Low
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Terminal

namespace CyclePartitionProof

/-!
# A seven-transition terminal inequality at rate 37

Use the weighted alternative as in EGScale.Closing. Each of the seven
boundary terms now retains its own order cap.
-/

namespace EGThirtySeven
open Finset

theorem close (n : ℕ) (N q : ℝ) (A u : ℕ → ℝ) (hN : 0 ≤ N)
    (nonneg : ∀ j < 7+n, 0 ≤ A j)
    (step : ∀ j < 7+n, A j = u j + A (j+1)) (last : A (7+n) = 0)
    (cap : ∀ j < 7, u j ≤ price j * ((1+0.016*(1/2)^j)*N))
    (finish : q ≤ (0.51 + 1.016 * 26.3) * N + A 0)
    (gap : ∀ j < n, q ≤ 37*N - (32.5/1.03)*u (7+j) + A j + 1.5*(1/2)^j*N) :
    q ≤ 37 * N := by
  let r : ℝ := 2613/2500
  have hr : 1 < r := by norm_num [r]
  have hprice : r^(7+1) * 1 ≤ (32.5/1.03) * (r-1) := by norm_num [r]
  rcases PrefixSelection.terminal_or_gap 7 n A u (fun j => 1.5*(1/2)^j*N) hr
      (by norm_num : (0:ℝ) ≤ (32.5/1.03)) hprice nonneg step last with ⟨j,hj,pay⟩ | tail
  · linarith only [gap j hj, pay]
  have hcap : r * (∑ j ∈ range 7, r^j * u j) ≤ 9.591 * N := by
    have h := Finset.sum_le_sum (s := range 7) fun j hj =>
      mul_le_mul_of_nonneg_left (cap j (mem_range.mp hj)) (pow_nonneg (by linarith : 0 ≤ r) j)
    refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r)).trans ?_
    norm_num [Finset.sum_range_succ, r, price, sample]
    linarith only [hN]
  have hgeom : (∑ j ∈ range n, (r*(1/2))^j) ≤ 2.1 := by
    rw [geom_sum_eq (by norm_num [r] : r*(1/2) ≠ 1)]
    apply (div_le_iff_of_neg (by norm_num [r])).mpr
    have hp : 0 ≤ (r*(1/2))^n := pow_nonneg (by norm_num [r]) _
    linarith only [hp, show r = 2613/2500 from rfl]
  have he : (∑ j ∈ range n, r^j * (1.5*(1/2)^j*N)) ≤ 2.1 * (1.5*N) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hgeom (by positivity : 0 ≤ 1.5*N))
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring)
  have hx := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ (32.5/1.03))
  have hy := mul_le_mul_of_nonneg_left he (by norm_num [r] : 0 ≤ r^(7+1))
  norm_num [r] at hx hy tail
  linarith only [finish, tail, hx, hy, hN]

end EGThirtySeven

end CyclePartitionProof
