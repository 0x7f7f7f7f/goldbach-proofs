import Conjectures.TriangleLogSaving.Ek04.FreqProjection
import Conjectures.TriangleLogSaving.Ek04.MixVariance

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EK04

variable {P : ℕ} [Fact P.Prime]

open Freq Transfer

theorem purity_sum_le (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40 * Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) (H K A B : ZMod P → ℝ)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hK : ∀ x, 0 ≤ K x ∧ K x ≤ 1)
    (hAH : ∀ x, (A x)^2 ≤ H x + (𝔼 t, H t)^2)
    (hBK : ∀ x, (B x)^2 ≤ K x + (𝔼 t, K t)^2)
    (hA : ∀ x, |A x| ≤ 1) (hB : ∀ x, |B x| ≤ 1) (η : ℝ)
    (hηH : ∀ i, ‖coeff (centered H) i‖ ≤ η)
    (hηK : ∀ i, ‖coeff (centered K) i‖ ≤ η)
    (hη : (∀ i, ‖coeff A i‖ ≤ η) ∨ (∀ i, ‖coeff B i‖ ≤ η)) :
    (∑ z ∈ S, box (kernel Z) (form A B z)) ≤
      10 * (16 * (𝔼 t, H t)^2 * (𝔼 t, K t)^2 + η^2) +
        (S.card : ℝ)*10*(S.card : ℝ)^2*(20*(Z : ℝ)^2+1)^2*η^2 := by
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
      (∑ z ∈ S, ∑ m, ‖coeff (mix Z z (delta A (3*d)) (delta B (2*d))) m‖^2) ≤
      10 * ((∑ i, amp A 3 d i) * ∑ j, amp B 2 d j) +
        (S.card : ℝ)*10 * ∑ u ∈ E, amp A 3 d u.1 * amp B 2 d u.2 := by
    refine (sum_le_sum fun z _ => proj_energy Z z hZ hpz h2 h3
      (delta A (3*d)) (delta B (2*d))).trans ?_
    exact sum_energies Z S hZ hP hs (amp A 3 d) (amp B 2 d)
      (amp_nonneg A 3 d) (amp_nonneg B 2 d)
  have havg :
      (𝔼 d : ZMod P, ∑ u ∈ E, amp A 3 d u.1 * amp B 2 d u.2) ≤
        (E.card : ℝ)*η^2 := by
    rw [expect_sum_comm]
    refine (sum_le_sum fun u _ => amp_pair_le A B hA hB η hη h2 h3 u.1 u.2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have hcard : (E.card : ℝ) ≤ (S.card : ℝ)^2 * (20*(Z : ℝ)^2+1)^2 := by
    exact_mod_cast exceptional_card Z S hZ hP hs
  simp_rw [box_eq_mix]
  rw [← expect_sum_comm]
  refine (expect_le_expect fun d _ => hsum d).trans ?_
  rw [expect_add_distrib, ← mul_expect, ← mul_expect]
  have hmain := mul_le_mul_of_nonneg_left
    (derivative_product H K A B hH hK hAH hBK η hηH hηK h2 h3) (by norm_num : (0 : ℝ) ≤ 10)
  have hle := mul_le_mul_of_nonneg_left
    (havg.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)))
    (show 0 ≤ (S.card : ℝ)*10 by positivity)
  exact (add_le_add hmain hle).trans_eq (by ring)

end EK04
