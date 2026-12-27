import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Core

open Finset S24
open scoped Classical
namespace OP
theorem smooth :
    (∀ W : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ W →
      (∀ u, 0 ≤ W u) →
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
      ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
        ∀ (P a0 t0 : ℕ), N0 ≤ P → a0 < (16*3*577 : ℕ) → t0 < (16*3*577 : ℕ) →
          let X : ℕ := P ^ 4
          let box : Finset (ℕ × ℕ) :=
            (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
              (fun ξ => ξ.1 % (16*3*577 : ℕ) = a0 ∧ ξ.2 % (16*3*577 : ℕ) = t0)
          let Wsum : ℝ := ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
          let Ep : ℕ → ℕ → ℝ := fun p N =>
            (∑ ξ ∈ box, if F0 ξ.1 ξ.2 % p = N % p then W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) else 0) -
            ((rho p N : ℝ) / ((p : ℝ) ^ 2)) * Wsum
          ∑ N ∈ Finset.Icc X (2 * X),
            (∑ p ∈ (Finset.Icc (P ^ 2 / 2) (2 * P ^ 2)).filter
              (fun p => p.Prime ∧ Nat.Coprime p (6 * 577 * N)), (((fun n : ℕ => if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0) p : ℤ) : ℝ) * Ep p N) ^ 2 ≤
            K * (X : ℝ) * (P : ℝ) ^ 3 / Real.log (P : ℝ)) := by
  intro W hW _ hs
  have hz : W = 0 := by
    apply AnalyticOnNhd.eq_of_eventuallyEq hW.analyticOnNhd analyticOnNhd_const (z₀ := 0)
    have h := (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
    filter_upwards [h] with u hu
    exact by_contra fun hn => (hs u hn).1.not_gt hu
  subst W
  refine ⟨1, one_pos, 32, le_rfl, ?_⟩
  intro P a0 t0 hP _ _
  have hp : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hl := Real.log_pos hp
  simp
  positivity

end OP
