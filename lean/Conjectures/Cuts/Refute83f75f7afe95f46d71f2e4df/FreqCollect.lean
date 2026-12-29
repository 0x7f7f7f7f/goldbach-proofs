import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqException
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqDelta

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

theorem sum_energies (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) (A B : ZMod P → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ j, 0 ≤ B j)
    (hA : (∑ i, A i) ≤ 1) (hB : (∑ j, B j) ≤ 1) :
    (∑ z ∈ S, ∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (A i * B j)) ≤
      10 + (S.card : ℝ)*10 * ∑ u ∈ exceptional Z S, A u.1 * B u.2 := by
  let W (u : ZMod P × ZMod P) := A u.1 * B u.2
  have hw (u : ZMod P × ZMod P) : 0 ≤ W u := mul_nonneg (ha _) (hb _)
  have hsum : (∑ u, W u) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [W, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (mul_le_mul hA hB (sum_nonneg fun j _ => hb j) zero_le_one).trans_eq (one_mul _)
  have ht (z : ℕ) :
      (∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (A i * B j)) =
      ∑ u, ((hit Z z u.1 u.2).card : ℝ) * W u := by
    rw [Fintype.sum_prod_type]
  simp_rw [ht]
  rw [sum_comm]
  calc
    _ ≤ ∑ u, (10 + if u ∈ exceptional Z S then (S.card : ℝ)*10 else 0) * W u := by
      refine sum_le_sum fun u _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_card_hit Z S hZ hP hs u.1 u.2) (hw u)
    _ = 10 * (∑ u, W u) + (S.card : ℝ)*10 * ∑ u ∈ exceptional Z S, W u := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
      rw [Finset.mul_sum]
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_right (by norm_num) hsum) _

def amp (H : ZMod P → ℝ) (a d i : ZMod P) : ℝ :=
  ‖coeff (delta H (a*d)) i‖ ^ 2

theorem amp_nonneg (H : ZMod P → ℝ) (a d i : ZMod P) : 0 ≤ amp H a d i :=
  sq_nonneg _

theorem amp_le_one (H : ZMod P → ℝ) (hH : ∀ x, |H x| ≤ 1) (a d i : ZMod P) :
    amp H a d i ≤ 1 := by
  exact (single_le_sum (f := amp H a d) (fun j _ => amp_nonneg _ _ _ j) (mem_univ i)).trans
    (delta_energy H hH (a*d))

theorem amp_pair_le (H K : ZMod P → ℝ)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (η : ℝ) (hη : (∀ i, ‖coeff H i‖ ≤ η) ∨ (∀ i, ‖coeff K i‖ ≤ η))
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0) (i j : ZMod P) :
    (𝔼 d, amp H 3 d i * amp K 2 d j) ≤ η^2 := by
  rcases hη with he | he
  · refine le_trans ?_ (coeff_delta_small H hH η he 3 i h3)
    exact expect_le_expect fun d _ => mul_le_of_le_one_right (amp_nonneg H 3 d i)
      (amp_le_one K hK 2 d j)
  · refine le_trans ?_ (coeff_delta_small K hK η he 2 j h2)
    exact expect_le_expect fun d _ => mul_le_of_le_one_left (amp_nonneg K 2 d j)
      (amp_le_one H hH 3 d i)

end Freq

end EG02
