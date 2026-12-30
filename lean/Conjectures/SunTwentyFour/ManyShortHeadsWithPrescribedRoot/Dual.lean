import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

-- The direct large sieve is the community MontgomeryVaughan1973AdditiveLargeSieveSharp
-- theorem (verified submission sub_18090ca87d868befaecbd8f883e07aaf).
open Finset
open scoped ComplexConjugate
namespace Heads
noncomputable section

def synth (Q : ℕ) (b : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑ q ∈ Icc 1 Q, ∑ r ∈ fr q, b q r * ph q r n

private lemma dual_aux {ι : Type} (s : Finset ι) (A : ι → ℕ → ℂ) (N : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ a : ℕ → ℂ,
      (∑ i ∈ s, ‖∑ n ∈ Icc 1 N, a n * A i n‖^2) ≤ C * ∑ n ∈ Icc 1 N, ‖a n‖^2)
    (b : ι → ℂ) :
    ∑ n ∈ Icc 1 N, ‖∑ i ∈ s, b i * A i n‖^2 ≤
      C * ∑ i ∈ s, ‖b i‖^2 := by
  let x n := ∑ i ∈ s, b i * A i n
  let R := ∑ n ∈ Icc 1 N, ‖x n‖^2
  let z i := ∑ n ∈ Icc 1 N, conj (x n) * A i n
  have nn : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have re : (R : ℂ) = ∑ i ∈ s, b i * z i := by
    unfold R z
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,←Complex.conj_mul']
    simp_rw [Finset.mul_sum]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun n _ => ?_
    change conj (x n) * (∑ i ∈ s, b i * A i n) = _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have nr : R ≤ ∑ i ∈ s, ‖b i‖ * ‖z i‖ := by
    calc
      R = ‖(R:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
      _ ≤ _ := by rw [re]; simpa only [norm_mul] using norm_sum_le s (fun i => b i*z i)
  have zz : (∑ i ∈ s, ‖z i‖^2) ≤ C*R := by
    simpa only [RCLike.norm_conj,Complex.norm_conj] using hc (fun n => conj (x n))
  have fin := calc
    R*R = R^2 := (sq R).symm
    _ ≤ _ := pow_le_pow_left₀ nn nr 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq s (fun i => ‖b i‖) (fun i => ‖z i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left zz (sum_nonneg fun _ _ => sq_nonneg _)
    _ = (C * ∑ i ∈ s, ‖b i‖^2) * R := by ring
  rcases nn.eq_or_lt with eq|lt
  · exact eq.ge.trans (mul_nonneg hC (sum_nonneg fun _ _ => sq_nonneg _))
  · exact le_of_mul_le_mul_right fin lt

theorem dual (N Q : ℕ) (hn : 1 ≤ N) (hq : 1 ≤ Q) (b : ℕ → ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, ‖synth Q b n‖^2 ≤
      ((N:ℝ) + Q^2) * ∑ q ∈ Icc 1 Q, ∑ r ∈ fr q, ‖b q r‖^2 := by
  let s : Finset (Σ _ : ℕ, ℕ) := (Icc 1 Q).sigma fr
  have h := dual_aux s (fun i => ph i.1 i.2) N ((N:ℝ)+Q^2) (by positivity) (by
    intro a
    unfold s
    rw [sum_sigma]
    refine le_trans (le_of_eq ?_) (le_trans (Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp N Q hn hq a) ?_)
    · refine sum_congr rfl fun q _ => sum_congr (by ext r; simp [fr]) fun r _ => ?_
      rfl
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    exact_mod_cast (show N-1+Q^2 ≤ N+Q^2 by omega)) (fun i => b i.1 i.2)
  simpa only [s,sum_sigma,synth] using h
