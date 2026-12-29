import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqProjection
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqCollect

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

open Freq

theorem purity_sum_le (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40 * Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) (H K : ZMod P → ℝ)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1) (η : ℝ)
    (hη : (∀ i, ‖coeff H i‖ ≤ η) ∨ (∀ i, ‖coeff K i‖ ≤ η)) :
    (∑ z ∈ S, box (kernel Z) (form H K z)) ≤
      10 + (S.card : ℝ)*10*(S.card : ℝ)^2*(20*(Z : ℝ)^2+1)^2*η^2 := by
  have hp : 3 < P := by nlinarith
  have hpz : Z ≤ P := by nlinarith
  have h2 : (2 : ZMod P) ≠ 0 := by
    have hx : ((2 : ℕ) : ZMod P) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      omega
    simpa using hx
  have h3 : (3 : ZMod P) ≠ 0 := by
    have hx : ((3 : ℕ) : ZMod P) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hp, ZMod.val_zero] at this
      omega
    simpa using hx
  let E : Finset (ZMod P × ZMod P) := exceptional Z S
  have hsum (d : ZMod P) :
      (∑ z ∈ S, ∑ m, ‖coeff (mix Z z (delta H (3*d)) (delta K (2*d))) m‖^2) ≤
      10 + (S.card : ℝ)*10 * ∑ u ∈ E, amp H 3 d u.1 * amp K 2 d u.2 := by
    refine (sum_le_sum fun z _ => proj_energy Z z hZ hpz h2 h3
      (delta H (3*d)) (delta K (2*d))).trans ?_
    exact sum_energies Z S hZ hP hs (amp H 3 d) (amp K 2 d)
      (amp_nonneg H 3 d) (amp_nonneg K 2 d) (delta_energy H hH _) (delta_energy K hK _)
  have havg :
      (𝔼 d : ZMod P, ∑ u ∈ E, amp H 3 d u.1 * amp K 2 d u.2) ≤
        (E.card : ℝ)*η^2 := by
    rw [expect_sum_comm]
    refine (sum_le_sum fun u _ => amp_pair_le H K hH hK η hη h2 h3 u.1 u.2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have hcard : (E.card : ℝ) ≤ (S.card : ℝ)^2 * (20*(Z : ℝ)^2+1)^2 := by
    exact_mod_cast exceptional_card Z S hZ hP hs
  simp_rw [box_eq_mix]
  rw [← expect_sum_comm]
  refine (expect_le_expect fun d _ => hsum d).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have hle := mul_le_mul_of_nonneg_left
    (havg.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)))
    (show 0 ≤ (S.card : ℝ)*10 by positivity)
  exact (add_le_add_right hle 10).trans_eq (by ring)

end EG02
