import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Defs

noncomputable section
open scoped Classical
open MeasureTheory
namespace AQ

theorem psi_zero (t : Ang) : psi t 0 = 1 := by simp [psi]

theorem psi_add (t : Ang) (a b : EIC.L) : psi t (a + b) = psi t a * psi t b := by
  simp only [psi, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_add,
    Complex.exp_add]

theorem psi_neg (t : Ang) (a : EIC.L) : psi t (-a) = (psi t a)⁻¹ := by
  simp [psi, neg_mul, Complex.exp_neg]

theorem psi_nsmul (t : Ang) (n : ℕ) (a : EIC.L) : psi t (n • a) = psi t a ^ n := by
  induction n with
  | zero => simp [psi_zero]
  | succ n ih => rw [succ_nsmul, psi_add, ih, pow_succ]

theorem psi_at_zero (a : EIC.L) : psi 0 a = 1 := by simp [psi]
theorem norm_psi (t : Ang) (a : EIC.L) : ‖psi t a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_psi (a : EIC.L) : Continuous (fun t : Ang => psi t a) := by
  unfold psi
  fun_prop

theorem continuous_delta : Continuous delta := by
  unfold delta
  exact continuous_finsetProd _ fun a _ =>
    ((continuous_const.sub (continuous_psi a)).norm).pow 2

theorem continuous_twist : Continuous twist := by
  exact continuous_matrix fun _ _ => continuous_const.mul (continuous_psi _)

private theorem integral_coord (m : ℤ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp ((m : ℂ) * Complex.I * (x : ℂ))) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self Real.pi_pos.le)]
  by_cases hm : m = 0
  · subst m
    simp [two_mul]
  rw [ite_eq_right hm, integral_exp_mul_complex
    (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)]
  have h : (m : ℂ) * Complex.I * (Real.pi : ℂ) =
      (m : ℂ) * Complex.I * ↑(-Real.pi) + m * (2 * Real.pi * Complex.I) := by
    rw [Complex.ofReal_neg]
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

theorem integral_psi (a : EIC.L) :
    (∫ t in box, psi t a) = if a = 0 then ((2 * Real.pi : ℝ) : ℂ) ^ 8 else 0 := by
  have hp (t : Ang) : psi t a =
      ∏ i, Complex.exp ((a i : ℂ) * Complex.I * (t i : ℂ)) := by
    rw [psi, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_right_comm]
  simp_rw [hp]
  rw [box, ← Set.pi_univ_Icc, MeasureTheory.volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : EIC.I => ℝ)
      (fun i x => Complex.exp ((a i : ℂ) * Complex.I * (x : ℂ)))]
  simp_rw [integral_coord]
  by_cases ha : a = 0
  · simp [ha, EIC.I]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  rw [ite_eq_right ha]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end AQ
