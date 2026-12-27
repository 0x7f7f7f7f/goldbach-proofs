import Mathlib
import Conjectures.Bsd.ClosureExportErAnalyticCut
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ComparisonUnboundedGain
import Conjectures.Goldbach.RhSchoenfeldPsi

/- SPDX-License-Identifier: Apache-2.0
   From openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RankCircuits/Analytic/PNT
   and the rational-prime normalization of the Stage 2 estimate.
   The isolated BSD extension of openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1
   supplies the zero line. The real estimates are the merged Schoenfeld bound
   and Mathlib's bound on the contribution of proper prime powers. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677

open Finset Real
open scoped Classical
open ErAnalyticCut.PNT
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis

/-- The rational zero exclusion uses the same analytic continuation as Mathlib. -/
theorem half_plane (s : ℂ) (hs : 1 / 2 < s.re) (hne : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h | h
  · exact riemannZeta_ne_zero_of_one_le_re h
  have line : CriticalLine := critical_line_of_comparison Primes.primeTarget
    hasDigitPrimes arithmeticBound gainLowerBound
  obtain ⟨g, hd, h1, agree, roots⟩ := line ℚ
  have hg : IsContinuation ℚ g := ⟨hd, h1, agree⟩
  intro zero
  have hz := (meromorphicZeta_zero_iff (g := g) hne).mp
    ((hg.meromorphicZeta_eq_riemannZeta hne).trans zero)
  exact hs.ne' (roots s (by linarith) h hz)

private theorem finite_logp_le (x : ℝ) : {p : Nat.Primes | logp p ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  apply Set.Finite.of_injOn _ Subtype.val_injective.injOn (Set.finite_Iio n)
  intro p (hp : logp p ≤ x)
  change p.val < n
  unfold logp at hp
  rw [log_le_iff_le_exp (by exact_mod_cast p.property.pos)] at hp
  exact_mod_cast hp.trans_lt hn

private def primesLE (x : ℝ) : Finset Nat.Primes := (finite_logp_le x).toFinset

private theorem mem_primesLE {x : ℝ} {p : Nat.Primes} :
    p ∈ primesLE x ↔ logp p ≤ x := Set.Finite.mem_toFinset _

private theorem W_eq_sum (x : ℝ) : W x = ∑ p ∈ primesLE x, logp p := by
  rw [W, tsum_eq_sum (s := primesLE x)]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_primesLE.mp hp)
  · exact fun p hp => ite_eq_right (mt mem_primesLE.mpr hp)

private theorem logp_nonneg (p : Nat.Primes) : 0 ≤ logp p :=
  log_nonneg (by exact_mod_cast p.property.one_lt.le)

theorem W_mono : Monotone W := by
  intro x y h
  rw [W_eq_sum, W_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primesLE.mpr ((mem_primesLE.mp hp).trans h))
    (fun p _ _ => logp_nonneg p)

theorem W_nonneg (x : ℝ) : 0 ≤ W x := by
  rw [W_eq_sum]
  exact sum_nonneg fun p _ => logp_nonneg p

theorem W_eq_theta (x : ℝ) : W x = Chebyshev.theta (exp x) := by
  rw [W_eq_sum, Chebyshev.theta]
  have hlog (p : Nat.Primes) : p ∈ primesLE x ↔ p.val ≤ ⌊exp x⌋₊ := by
    rw [mem_primesLE, logp, log_le_iff_le_exp (by exact_mod_cast p.property.pos),
      Nat.le_floor_iff (exp_pos x).le]
  refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.property.pos, (hlog p).mp hp⟩, p.property⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro n hn
    obtain ⟨h, hp⟩ := mem_filter.mp hn
    exact ⟨⟨n, hp⟩, (hlog ⟨n, hp⟩).mpr (mem_Ioc.mp h).2, rfl⟩
  · intro p _
    rfl

private theorem large_bound (x : ℝ) (hx : 0 ≤ x) (hX : 73.2 ≤ exp x) :
    |W x - exp x| ≤ 3 * exp (x / 2) * (1 + x)^2 := by
  have psi : |Chebyshev.psi (exp x) - exp x| ≤
      √(exp x) * (log (exp x)) ^ 2 / (8 * Real.pi) := by
    have eq : Finset.Ioc 0 ⌊exp x⌋₊ = Finset.Icc 1 ⌊exp x⌋₊ := by
      ext n
      simp [Nat.succ_le_iff]
    rw [Chebyshev.psi, eq]
    exact Conjectures.Goldbach.RhSchoenfeldPsi half_plane _ hX
  have tail := Chebyshev.psi_sub_theta_le (one_le_exp hx)
  rw [log_exp, ← exp_half] at tail psi
  have hpsi := psi.trans (div_le_self (by positivity)
    (show 1 ≤ 8 * Real.pi by linarith [Real.pi_gt_three]))
  have h₁ := Chebyshev.theta_le_psi (exp x)
  have h₂ : 2 * exp (x/2) * x + exp (x/2) * x^2 ≤ 3 * exp (x/2) * (1+x)^2 := by
    nlinarith [exp_pos (x/2), mul_nonneg (exp_pos (x/2)).le hx,
      mul_nonneg (exp_pos (x/2)).le (sq_nonneg x)]
  rw [W_eq_theta, abs_le]
  constructor <;> linarith [abs_le.mp hpsi, mul_nonneg (exp_pos (x/2)).le hx]

/-- Effective prime estimate with no additional arithmetic hypotheses. -/
theorem unconditional_pntEffective : ErAnalyticCut.PNT.Effective := by
  let K := max 3 (W 74 + 74)
  have hk : 3 ≤ K := le_max_left _ _
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hk
  refine ⟨K, hK, ?_⟩
  intro x hx
  rcases le_or_gt 73.2 (exp x) with hX | hX
  · exact (large_bound x hx hX).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (exp_pos _).le) (sq_nonneg _))
  · have hx₂ : x ≤ 74 := by linarith [add_one_le_exp x]
    have hsmall : |W x - exp x| ≤ W 74 + 74 := by
      rw [abs_le]
      constructor <;> linarith [W_mono hx₂, W_nonneg x, exp_pos x]
    have hunit : 1 ≤ exp (x / 2) * (1 + x)^2 :=
      one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity))
        (one_le_pow₀ (by linarith))
    rw [mul_assoc]
    exact (hsmall.trans (le_max_right _ _)).trans (le_mul_of_one_le_right hK.le hunit)

end Conjectures.Bsd.SpineP677
end
