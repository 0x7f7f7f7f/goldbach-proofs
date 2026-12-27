import Mathlib
import Conjectures.CenterManuscripts.HqqContactHeight
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Heights
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Projection

namespace HqqContact

open Height HqqContactHeightAux

/-- Retain the multiplicative height from the cubic estimate, before
passing to logarithms. The exponent gap is 36 minus 35. -/
theorem cancel_height {h r m U V : ℝ} (hh : 0 < h) (hr : 0 ≤ r)
    (hu : 0 < U)
    (hc : h^3 ≤ U * r^(1 + (1:ℝ)/6)) (hd : r^2 ≤ V * h^5 * m) :
    h ≤ U^12 * V^7 * m^7 := by
  have hrp : (r^(1 + (1:ℝ)/6))^12 = (r^2)^7 := by
    rw [← Real.rpow_mul_natCast hr,
      show (1 + (1:ℝ)/6) * ↑(12:ℕ) = ↑(14:ℕ) by norm_num,
      Real.rpow_natCast, ← pow_mul]
  apply le_of_mul_le_mul_right _ (pow_pos hh 35)
  calc
    h * h^35 = (h^3)^12 := by ring
    _ ≤ (U * r^(1 + (1:ℝ)/6))^12 := pow_le_pow_left₀ (by positivity) hc _
    _ = U^12 * (r^2)^7 := by rw [mul_pow, hrp]
    _ ≤ U^12 * (V * h^5 * m)^7 := by gcongr
    _ = _ := by ring

theorem estimate_nonzero : ∃ C : ℝ, 0 < C ∧ ∀ x : ℚ, G x ≠ 0 →
    mulHeight₁ x ≤ C * (M x : ℝ)^7 := by
  obtain ⟨K, hk, ha⟩ := signed_abc
  let U := 8 * (2 * 32^3) * K
  let V := (Nat.factorial 25 : ℝ)^2 * 6^5
  have hf := Nat.factorial_pos 25
  have hu : 0 < U := by unfold U; positivity
  have hv : 0 < V := by unfold V; positivity
  refine ⟨U^12 * V^7, by positivity, fun x hx => ?_⟩
  have ht : T x.num x.den ≠ 0 := by
    have h := Rat.num_ne_zero.mpr hx
    rw [num_eq] at h
    exact left_ne_zero_of_mul h
  have hc := cubic_bound hk ha x.num x.den (by exact_mod_cast x.den_pos)
    (by simpa only [Int.natAbs_natCast] using x.reduced) ht
  rw [Int.natAbs_natCast] at hc
  have hr := radical_real x hx ht
  have hh : 0 < (↑(max x.num.natAbs x.den) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le x.den_pos (le_max_right _ _))
  rw [Rat.mulHeight₁_eq_max]
  exact cancel_height hh (by positivity) hu hc hr

theorem finite_roots : {q : ℚ | G q = 0}.Finite := by
  classical
  let s : Finset ℚ := {1, -1, 3, -3, 5, -5}
  refine s.finite_toSet.subset ?_
  intro q hq
  have h : (q-1)*(q+1)*(q-3)*(q+3)*(q-5)*(q+5) = 0 := by
    rw [show (q-1)*(q+1)*(q-3)*(q+3)*(q-5)*(q+5) = G q by unfold G; ring]
    exact hq
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h
  simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem price : ∃ B : ℝ, Price M B := by
  obtain ⟨C, hc, hb⟩ := estimate_nonzero
  obtain ⟨K, hk⟩ := (finite_roots.image logHeight₁).bddAbove
  refine ⟨max K (Real.log C), fun x => ?_⟩
  have hm : 0 < M x := odd_prod_pos _
  refine ⟨hm, ?_⟩
  by_cases hx : G x = 0
  · have hK : logHeight₁ x ≤ K := hk ⟨x, hx, rfl⟩
    have hp := Real.log_nonneg (show 1 ≤ (M x : ℝ) from Nat.one_le_cast.mpr hm)
    linarith [le_max_left K (Real.log C)]
  have he := Real.log_le_log (mulHeight₁_pos x) (hb x hx)
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at he
  rw [logHeight₁_eq_log_mulHeight₁]
  push_cast at he
  exact he.trans (add_le_add_left (le_max_right _ _) _)

end HqqContact

/- The square-denominator criterion and the choice of quadratic field
come from Bhargava and Burungale, arXiv:2611.16130v2. Only first-order
contact is used here. A height estimate and a finite correction give an
existential definition directly from the integer index on the curve. -/

namespace HqqSyntax

open HqqFilter

theorem integer_of_test_on {c : ℕ} (hmod : c = 17 ∨ c = 173)
    {τ : Test} (ht : Described τ) (hs : Safe τ)
    (hc : Sufficient τ c) : HqqWitness.IntegerTest := by
  obtain ⟨B,hB⟩ := HqqContact.price
  exact using_price hmod ht hs hc (B := B) hB

end HqqSyntax
