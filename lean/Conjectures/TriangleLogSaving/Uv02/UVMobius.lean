import Mathlib

open Finset

/-! The odd Möbius factor in the primitive count for UV02. -/

open ArithmeticFunction Filter Finset
open scoped Topology

namespace UVMobius

/-- The value at zero is zero, in agreement with natural-number indexing of L-series. -/
noncomputable abbrev term (d : ℕ) : ℝ :=
  if Odd d then (moebius d : ℝ) / (d : ℝ) ^ 2 else 0

lemma abs_term_le (d : ℕ) : |term d| ≤ 1 / (d : ℝ) ^ 2 := by
  by_cases hd : Odd d
  · rw [term, ite_eq_left hd, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (abs_moebius_le_one (n := d))
  · rw [term, ite_eq_right hd, abs_zero]
    positivity

theorem summable_term : Summable term := by
  apply hasSum_zeta_two.summable.of_norm_bounded
  simpa only [Real.norm_eq_abs] using abs_term_le

theorem summable_abs_term : Summable (fun d : ℕ => |term d|) :=
  summable_term.abs

private lemma principal_two (d : ℕ) :
    (1 : DirichletCharacter ℂ 2) d = if Odd d then 1 else 0 := by
  have h : IsUnit (d : ZMod 2) ↔ Odd d :=
    (ZMod.isUnit_iff_coprime d 2).trans Nat.coprime_two_right
  split_ifs with hd
  · exact MulChar.one_apply (h.mpr hd)
  · exact MulChar.map_nonunit _ (mt h.mp hd)

private lemma principal_two_series :
    LSeries (fun n : ℕ => ((1 : DirichletCharacter ℂ 2) n : ℂ)) 2 = (Real.pi : ℂ) ^ 2 / 8 := by
  rw [← DirichletCharacter.LFunction_eq_LSeries _ (by norm_num : 1 < (2 : ℂ).re)]
  change DirichletCharacter.LFunctionTrivChar 2 2 = _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by norm_num),
    Nat.prime_two.primeFactors, prod_singleton, Complex.cpow_neg, Complex.cpow_two,
    riemannZeta_two]
  push_cast
  ring

private lemma twisted_series :
    LSeries ((fun n : ℕ => ((1 : DirichletCharacter ℂ 2) n : ℂ)) *
      (fun n : ℕ => (moebius n : ℂ))) 2 = ((∑' d, term d : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro d
  rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_two,
    Pi.mul_apply, principal_two]
  by_cases hd : Odd d <;> simp [term, hd]

/-- The principal character modulo two removes the Euler factor at two. -/
theorem tsum_odd_moebius :
    (∑' d : ℕ, if Odd d then (moebius d : ℝ) / (d : ℝ) ^ 2 else 0) =
      8 / Real.pi ^ 2 := by
  change (∑' d, term d) = _
  have h := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ 2)
    (by norm_num : 1 < (2 : ℂ).re)
  rw [principal_two_series, twisted_series] at h
  have hr : Real.pi ^ 2 / 8 * (∑' d, term d) = 1 := by exact_mod_cast h
  apply (eq_div_iff (by positivity : Real.pi ^ 2 ≠ 0)).mpr
  linarith

theorem hasSum_term : HasSum term (8 / Real.pi ^ 2) := by
  rw [← tsum_odd_moebius]
  exact summable_term.hasSum

private lemma sum_Icc_eq_range (D : ℕ) :
    ∑ d ∈ Icc 1 D, term d = ∑ d ∈ range (D + 1), term d := by
  have h : insert 0 (Icc 1 D) = range (D + 1) := by
    ext d
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  rw [← h, sum_insert (by simp)]
  simp [term]

theorem tendsto_sum_Icc :
    Tendsto (fun D : ℕ => ∑ d ∈ Icc 1 D, term d) atTop (𝓝 (8 / Real.pi ^ 2)) := by
  simp_rw [sum_Icc_eq_range]
  exact hasSum_term.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- An absolute tail bound, including all odd indices strictly larger than D. -/
theorem abs_tail_le {D : ℕ} (hD : 0 < D) :
    (∑' i : ℕ, |term (i + (D + 1))|) ≤ 1 / (D : ℝ) := by
  have hs := (summable_nat_add_iff (D + 1)).mpr summable_abs_term
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun n => ?_
  let g (i : ℕ) : ℝ := 1 / ((i : ℝ) + D)
  calc
    _ ≤ ∑ i ∈ range n, (g i - g (i + 1)) := by
      refine sum_le_sum fun i _ => (abs_term_le _).trans ?_
      simp only [g, Nat.cast_add, Nat.cast_one]
      rw [show (i : ℝ) + 1 + D = i + D + 1 by ring, ← add_assoc]
      have hx : (0 : ℝ) < (i : ℝ) + D := by positivity
      field_simp
      linarith
    _ = g 0 - g n := sum_range_sub' g n
    _ ≤ 1 / (D : ℝ) := by simpa [g] using sub_le_self (g 0) (show 0 ≤ g n by
      unfold g
      positivity)

theorem abs_sum_Icc_sub_le {D : ℕ} (hD : 0 < D) :
    |(∑ d ∈ Icc 1 D, term d) - 8 / Real.pi ^ 2| ≤ 1 / (D : ℝ) := by
  have h := summable_term.sum_add_tsum_nat_add (D + 1)
  rw [hasSum_term.tsum_eq] at h
  rw [sum_Icc_eq_range, ← h, sub_add_cancel_left, abs_neg]
  have hs := (summable_nat_add_iff (D + 1)).mpr summable_term
  refine le_trans ?_ (abs_tail_le hD)
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm

end UVMobius
