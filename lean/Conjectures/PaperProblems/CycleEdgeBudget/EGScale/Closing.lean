import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Iterate
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Terminal

namespace CyclePartitionProof

/-!
Weight each piece by its actual sample cost. The final seven terms
carry different prices. Earlier terms have price at most 1.03.
-/

namespace EGScale
open Finset SimpleGraph EGReview

theorem price_tail (j : ℕ) : price (7+j) ≤ 1.03 := by
  have h : sampleExp (7+j) = 12 := min_eq_right (by omega)
  norm_num [price, sample, h]

private theorem close (n : ℕ) (N q : ℝ) (A u : ℕ → ℝ) (hN : 0 ≤ N)
    (nonneg : ∀ j < 7+n, 0 ≤ A j)
    (step : ∀ j < 7+n, A j = u j + A (j+1)) (last : A (7+n) = 0)
    (cap : ∀ j < 7, u j ≤ price j * (1.016 * N))
    (finish : q ≤ (0.51 + 1.016 * 27) * N + A 0)
    (gap : ∀ j < n, q ≤ 38*N - 32*u (7+j) + A j + 1.5*(1/2)^j*N) :
    q ≤ 38 * N := by
  let r : ℝ := 209/200
  have hr : 1 < r := by norm_num [r]
  have hprice : r^(7+1) * 1 ≤ 32 * (r-1) := by norm_num [r]
  rcases PrefixSelection.terminal_or_gap 7 n A u (fun j => 1.5*(1/2)^j*N) hr
      (by norm_num : (0:ℝ) ≤ 32) hprice nonneg step last with ⟨j,hj,pay⟩ | tail
  · linarith only [gap j hj, pay]
  have hcap : r * (∑ j ∈ range 7, r^j * u j) ≤ 9.59 * N := by
    have h := Finset.sum_le_sum (s := range 7) fun j hj =>
      mul_le_mul_of_nonneg_left (cap j (mem_range.mp hj)) (pow_nonneg (by linarith : 0 ≤ r) j)
    refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r)).trans ?_
    norm_num [Finset.sum_range_succ, r, price, sample, sampleExp]
    linarith only [hN]
  have hgeom : (∑ j ∈ range n, (r*(1/2))^j) ≤ 2.1 := by
    rw [geom_sum_eq (by norm_num [r] : r*(1/2) ≠ 1)]
    apply (div_le_iff_of_neg (by norm_num [r])).mpr
    have hp : 0 ≤ (r*(1/2))^n := pow_nonneg (by norm_num [r]) _
    linarith only [hp, show r = 209/200 from rfl]
  have he : (∑ j ∈ range n, r^j * (1.5*(1/2)^j*N)) ≤ 2.1 * (1.5*N) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hgeom (by positivity : 0 ≤ 1.5*N))
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring)
  have hx := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 32)
  have hy := mul_le_mul_of_nonneg_left he (by norm_num [r] : 0 ≤ r^(7+1))
  norm_num [r] at hx hy tail
  linarith only [finish, tail, hx, hy, hN]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : ℕ → Scale V} {m : ℕ} {G : SimpleGraph V} {r : Run V}

/-- The folded partition is allowed to replace the earlier piece payment. -/
def Run.Folding (r : Run V) (G : SimpleGraph V) (s : ℕ → Scale V) (m : ℕ) : Prop :=
  ∀ i : ℕ, i + 7 < m → ∃ k : ℕ, Parts G k ∧
    (k : ℝ) ≤ 38 * Fintype.card V - 33 * r.mass i + r.spent s (i + 8) +
      1.5 * (1 / 2) ^ (m - (i + 8)) * Fintype.card V

theorem Run.Valid.conclude (hr : r.Valid G s m) (hs : Schedule s m)
    (hf : r.Folding G s m) : Parts G (38 * Fintype.card V) := by
  let A (j : ℕ) := r.spent s (m - j)
  let u (j : ℕ) := if j < m then price j * r.mass (m - (j + 1)) else 0
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  have hA (j : ℕ) (_ : j < 7 + (m - 7)) : 0 ≤ A j := by
    apply Finset.sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    rw [hs.paid i (by omega)]
    exact mul_nonneg (price_pos _).le (by unfold Run.mass; positivity)
  have hstep (j : ℕ) (_ : j < 7 + (m - 7)) : A j = u j + A (j + 1) := by
    unfold A u
    split
    · rw [show m - j = m - (j + 1) + 1 by omega, Run.spent, sum_range_succ,
        hs.paid _ (by omega), show m - (m - (j + 1) + 1) = j by omega, add_comm]
      rfl
    · rw [show m - j = 0 by omega, show m - (j + 1) = 0 by omega, zero_add]
  have hlast : A (7 + (m - 7)) = 0 := by
    unfold A
    rw [show m - (7 + (m - 7)) = 0 by omega]
    simp [Run.spent]
  have hcap (j : ℕ) (_ : j < 7) : u j ≤ price j * (1.016 * Fintype.card V) := by
    unfold u
    split
    · exact mul_le_mul_of_nonneg_left (hr.mass_cap hs _ (by omega)) (price_pos j).le
    · exact mul_nonneg (price_pos j).le (by positivity)
  have hgap (j : ℕ) (hj : j < m - 7) :
      (partCost G : ℝ) ≤ 38 * Fintype.card V - 32 * u (7 + j) + A j +
        1.5 * (1 / 2) ^ j * Fintype.card V := by
    let i := m - (7 + j + 1)
    obtain ⟨k, hk, hbound⟩ := hf i (by unfold i; omega)
    rw [show m - (i + 8) = j by unfold i; omega,
      show i + 8 = m - j by unfold i; omega] at hbound
    rw [show u (7 + j) = price (7+j) * r.mass i by unfold u; rw [ite_eq_left (by omega)]]
    have h0 : 0 ≤ r.mass i := by unfold Run.mass; positivity
    refine (Nat.cast_le.mpr hk.cost_le).trans (hbound.trans ?_)
    unfold A
    linarith only [h0, mul_le_mul_of_nonneg_right (price_tail j) h0]
  have h := close (m - 7) (Fintype.card V) (partCost G) A u hn
    hA hstep hlast hcap (hr.finish hs) hgap
  exact (cost_parts G).mono (by exact_mod_cast h)

end EGScale

end CyclePartitionProof
