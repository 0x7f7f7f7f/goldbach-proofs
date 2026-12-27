import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.PolynomialCase

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable {I J : Type} [Fintype I] [Fintype J]

abbrev constantMat : Mat K →+* Mat (RatFunc K) := RatFunc.C.mapMatrix

lemma constant_entry (H : Mat K) (i j : Fin 2) :
    CGU.qbd (constantMat H i j) :=
  Or.inr (RatFunc.intDegree_C _).le

lemma small_left (H : Mat K) {Y : Mat (RatFunc K)} (h : ∀ i j, CGU.qsm (Y i j)) (i j : Fin 2) :
    CGU.qsm ((constantMat H * Y) i j) := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  apply CGU.qsm_add <;> rw [mul_comm] <;> exact CGU.qsm_mul_bd (h _ _) (constant_entry _ _ _)

lemma small_right (H : Mat K) {Y : Mat (RatFunc K)} (h : ∀ i j, CGU.qsm (Y i j)) (i j : Fin 2) :
    CGU.qsm ((Y * constantMat H) i j) := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  apply CGU.qsm_add <;> exact CGU.qsm_mul_bd (h _ _) (constant_entry _ _ _)

lemma small_conj {H J : Mat K} (he : H*J=1) {Y : Mat (RatFunc K)} (h : CGU.qK Y) :
    CGU.qK (constantMat H * Y * constantMat J) := by
  have he' : constantMat H * Y * constantMat J - 1 =
      constantMat H * (Y-1) * constantMat J := by
    rw [mul_sub, mul_one, sub_mul, ← map_mul, he, map_one]
  intro i j
  rw [he']
  exact small_right J (small_left H h) i j

lemma conj_iff (H : Mat K) (hh : H.det ≠ 0) (Y : Mat (RatFunc K)) :
    CGU.qK ((constantMat H)⁻¹ * Y * constantMat H) ↔ CGU.qK Y := by
  have h1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hh)
  have h2 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hh)
  have h3 : (constantMat H)⁻¹ = constantMat H⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul,h1,map_one]
  rw [h3]
  refine ⟨fun h => ?_,small_conj h1⟩
  have h' := small_conj h2 h
  rw [← mul_assoc, ← mul_assoc, ← map_mul, h2, map_one, one_mul, mul_assoc,
    ← map_mul,h2,map_one,mul_one] at h'
  exact h'

lemma count_const (Q : K[X]) (A B : Mat (RatFunc K)) (H : Mat K) (hh : H.det ≠ 0) :
    Nat.card (CGU.Sg Q (A*constantMat H) (B*constantMat H)) = Nat.card (CGU.Sg Q A B) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) fun Z => ?_
  change (Z.det=1 ∧ Q ∣ Z 1 0 ∧ CGU.qK ((A*constantMat H)⁻¹ * (Z.map rat) * (B*constantMat H))) ↔
    (Z.det=1 ∧ Q ∣ Z 1 0 ∧ CGU.qK (A⁻¹ * (Z.map rat) * B))
  rw [Matrix.mul_inv_rev, ← mul_assoc _ B, mul_assoc _ A⁻¹, mul_assoc (constantMat H)⁻¹, conj_iff H hh]

lemma gram_const (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ) (H : Mat K)
    (hh : H.det ≠ 0) :
    gram Q (fun i => A i * constantMat H) z = gram Q A z := by
  simp only [gram,count_const Q _ _ H hh]

lemma gram_smul (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ) (r : RatFunc K)
    (hr : r ≠ 0) :
    gram Q (fun i => r • A i) z = gram Q A z := by
  simp only [gram,CGU.sg_smul Q _ _ _ hr]

lemma gram_equiv (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ) (e : J ≃ I) :
    gram Q (fun j => A (e j)) (fun j => z (e j)) = gram Q A z := by
  unfold gram
  rw [← Equiv.sum_comp e (fun i => ∑ j, (Nat.card (CGU.Sg Q (A i) (A j)):ℂ) * starRingEnd ℂ (z i) * z j)]
  refine congrArg (fun w : ℂ => |w.re|) (sum_congr rfl fun i _ => ?_)
  exact Equiv.sum_comp e (fun j => (Nat.card (CGU.Sg Q (A (e i)) (A j)):ℂ) * starRingEnd ℂ (z (e i)) * z j)

end Shell
