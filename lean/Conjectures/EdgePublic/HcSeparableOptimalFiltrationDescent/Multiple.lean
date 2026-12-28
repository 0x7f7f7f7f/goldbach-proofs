import Mathlib

noncomputable section
namespace OptDesc
open Polynomial

private theorem eval_integral {B T : Type} [CommRing B] [CommRing T] [Algebra B T]
    (x : T) (hx : IsIntegral B x) (p : Polynomial B) : IsIntegral B (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact (isIntegral_algebraMap).mul (hx.pow _)

theorem multiple (B T : Type) [CommRing B] [Nontrivial B] [CommRing T] [IsDomain T] [Algebra B T]
    [Algebra.IsStandardEtale B T] (h : T) (hh : h ≠ 0) : ∃ g : B, g ≠ 0 ∧ h ∣ algebraMap B T g := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (StandardEtalePresentation B T))
  obtain ⟨p, n, e⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x h
  have hi : IsIntegral B P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  have hv : aeval P.x p ≠ 0 := by
    rw [← e]
    exact mul_ne_zero hh (P.hasMap.2.pow n).ne_zero
  obtain ⟨g,hg,hd⟩ := (eval_integral P.x hi p).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hv)
  exact ⟨g,hg,dvd_trans ⟨_, e.symm⟩ hd⟩

end OptDesc
