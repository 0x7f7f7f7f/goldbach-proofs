import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Core

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable (A : Profile K R) (M : ℕ)

def eo : ℝ := ∑ i ∈ range M, ‖A (i,none)‖^2
def ei : ℝ := ∑ i ∈ range M, ∑ u : K, ‖A (i,some u)‖^2
def es : ℝ := ∑ i ∈ range M, ‖incoming A i‖^2
def E : ℝ := eo A M + ei A M

lemma eo_nonneg : 0 ≤ eo A M := by unfold eo; positivity
lemma ei_nonneg : 0 ≤ ei A M := by unfold ei; positivity
lemma E_nonneg : 0 ≤ E A M := add_nonneg (eo_nonneg _ _) (ei_nonneg _ _)
lemma eo_le : eo A M ≤ E A M := le_add_of_nonneg_right (ei_nonneg _ _)
lemma ei_le : ei A M ≤ E A M := le_add_of_nonneg_left (eo_nonneg _ _)

lemma es_le : es A M ≤ q K * ei A M := by
  rw [es, ei, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [incoming]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun u : K => ‖A (s,some u)‖))

variable {A M}

lemma Within.bdd (ha : Within A M) : Bdd A (Real.sqrt (E A M)) := by
  rintro ⟨s,c⟩
  by_cases hs : s < M
  · rw [Real.le_sqrt (norm_nonneg _) (E_nonneg _ _)]
    rcases c with _ | u
    · exact (single_le_sum (f := fun s => ‖A (s,none)‖^2)
        (fun i _ => sq_nonneg _) (mem_range.mpr hs)).trans (eo_le _ _)
    · refine le_trans ?_ (ei_le _ _)
      refine le_trans (single_le_sum (f := fun v => ‖A (s,some v)‖^2)
        (fun i _ => sq_nonneg _) (mem_univ u)) ?_
      exact single_le_sum (f := fun i => ∑ v, ‖A (i,some v)‖^2)
        (fun i _ => by positivity) (mem_range.mpr hs)
  · rw [ha (s,c) (by cases c <;> simp only [depth] <;> omega), norm_zero]
    exact Real.sqrt_nonneg _

lemma Within.shift (ha : Within A M) :
    (∑ s ∈ range M, ‖incoming A (s+1)‖^2) ≤ es A M := by
  have hz : incoming A M = 0 := sum_eq_zero fun _ _ => ha _ (by rw [depth]; omega)
  have h := sum_range_succ' (fun s => ‖incoming A s‖^2) M
  rw [sum_range_succ, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  rw [es, h]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma eo_next (A : Profile K R) (M : ℕ) :
    eo (advance π A) M ≤ eo A M + ‖advance π A (0,none)‖^2 := by
  let a := advance π A
  have h := sum_range_succ' (fun s => ‖a (s,none)‖^2) M
  rw [sum_range_succ] at h
  have h' : (∑ s ∈ range M, ‖a (s+1,none)‖^2) ≤ eo A M := by
    refine sum_le_sum fun s _ => ?_
    rw [show a = advance π A by rfl, advance_out]
    exact pow_le_pow_left₀ (norm_nonneg _) (P_norm _ _ _) _
  refine le_trans (le_add_of_nonneg_right (sq_nonneg ‖a (M,none)‖)) ?_
  unfold eo
  rw [h]
  exact add_le_add_left h' _

lemma ei_next (ha : Within A M) :
    ei (advance π A) M ≤ es A M + q K * eo A M := by
  refine le_trans ?_ (add_le_add_left ha.shift (q K * eo A M))
  rw [ei, eo, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [sum_units_zero]
  simp only [advance_in, advance_turn]
  refine add_le_add_right ?_ _
  refine (sum_le_sum fun u _ => pow_le_pow_left₀ (norm_nonneg _)
    (branch_norm π (s+1) u (A (s,none))) 2).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (units_le K) (sq_nonneg _)

lemma sq_triangle {f g : ℕ → ℝ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : (∑ i ∈ range M, f i ^ 2) ≤ x^2)
    (hg : (∑ i ∈ range M, g i ^ 2) ≤ y^2) :
    (∑ i ∈ range M, (f i + g i)^2) ≤ (x+y)^2 := by
  have h := (sum_mul_sq_le_sq_mul_sq (range M) f g).trans
    (mul_le_mul hf hg (by positivity) (sq_nonneg _))
  rw [← mul_pow] at h
  have h' : (∑ i ∈ range M, f i * g i) ≤ x*y :=
    le_of_sq_le_sq h (mul_nonneg hx hy)
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  nlinarith

lemma es_next (ha : Within A M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : es A M ≤ x^2) (ho : eo A M ≤ y^2) :
    es (advance π A) M ≤ (x + q K * y)^2 := by
  let f := fun i => ‖incoming A (i+1)‖
  let g := fun i => q K * ‖A (i,none)‖
  have hq := q_pos K
  have hg : (∑ i ∈ range M, g i ^ 2) ≤ (q K * y)^2 := by
    simp only [g, mul_pow, ← mul_sum]
    exact mul_le_mul_of_nonneg_left ho (sq_nonneg _)
  refine le_trans ?_ (sq_triangle (f := f) hx (by positivity) (ha.shift.trans hs) hg)
  refine sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [← W_norm, W_next]
  refine (norm_add_le _ _).trans ?_
  rw [W_norm]
  exact add_le_add_right (back_norm _ _ _) _

end Shell
