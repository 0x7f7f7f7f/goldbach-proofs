import Conjectures.TriangleLogSaving.Ze02.Mobius.Series

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped ArithmeticFunction.Moebius
namespace GridStability.Mobius

def pair (f : ℝ → ℝ) (r : ℝ) (p : ℕ × ℕ) : ℝ :=
  damp (1/2) p.1 * piece f p.2 (r + Real.log p.1)

theorem pair_eq (f : ℝ → ℝ) (r : ℝ) (p : ℕ × ℕ) :
    pair f r p = (μ p.2 : ℝ) *
      (damp (1/2) (p.1*p.2) * f (r + Real.log (p.1*p.2 : ℕ))) := by
  rw [pair, piece, coeff, damp_mul]
  by_cases h : p.1 = 0
  · simp only [h, damp_zero (by norm_num : (0:ℝ) < 1/2), zero_mul, mul_zero]
  by_cases k : p.2 = 0
  · simp only [k, damp_zero (by norm_num : (0:ℝ) < 1/2), zero_mul, mul_zero]
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ← add_assoc]
  ring

theorem pair_summable {f : ℝ → ℝ} (hb : bounded f) (r : ℝ) :
    Summable (pair f r) := by
  have hs := summable_damp (by norm_num : (1:ℝ) < 3/2)
  have hn : 0 ≤ damp (3/2) := fun d => damp_nonneg _ d
  refine Summable.of_norm_bounded ((hs.mul_of_nonneg hs hn hn).mul_right (Real.exp (-r))) ?_
  intro p
  have hf : ∀ x, |f x| ≤ 1 * Real.exp (-|x|) := by simpa only [one_mul] using value_bound hb
  rw [pair, norm_mul, Real.norm_eq_abs, abs_of_nonneg (damp_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_left (piece_bound hf _ _) (damp_nonneg _ _)).trans_eq ?_
  have he := damp_shift (a := 1) zero_lt_one r p.1
  rw [one_mul, one_mul, show (1:ℝ) + 1/2 = 3/2 by norm_num] at he
  rw [one_mul, mul_left_comm, he]
  ring

theorem divisor_cancel (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, (μ p.2 : ℝ)) = if n = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ j => (μ j : ℝ)), ← Int.cast_sum,
    ← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem pair_fiber (f : ℝ → ℝ) (r : ℝ) (n : ℕ) :
    (∑' p : ↥((fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n}), pair f r p) =
      if n = 1 then f r else 0 := by
  classical
  let S := (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n}
  rw [tsum_subtype]
  have hz (p : ℕ × ℕ) (hp : p ∉ n.divisorsAntidiagonal) :
      S.indicator (pair f r) p = 0 := by
    by_cases h : p ∈ S
    · rw [Set.indicator_of_mem h, pair_eq]
      change p.1*p.2 = n at h
      have hn : n = 0 := by
        by_contra hn
        exact hp (Nat.mem_divisorsAntidiagonal.mpr ⟨h, hn⟩)
      rw [h, hn, damp_zero (by norm_num : (0:ℝ) < 1/2), zero_mul, mul_zero]
    exact Set.indicator_of_notMem h _
  rw [tsum_eq_sum hz]
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, (μ p.2 : ℝ) *
        (damp (1/2) n * f (r + Real.log n)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [Set.indicator_of_mem (show p ∈ S from he), pair_eq, he]
    _ = _ := by
      rw [← Finset.sum_mul, divisor_cancel]
      by_cases h : n = 1 <;> simp [h, damp]

theorem inversion {f : ℝ → ℝ} (hb : bounded f) (r : ℝ) :
    f r = ∑' d : ℕ, damp (1/2) d * W f (r + Real.log d) := by
  have hs := pair_summable hb r
  have h := (hs.hasSum.tsum_fiberwise fun p => p.1*p.2).tsum_eq
  simp_rw [pair_fiber f r] at h
  rw [tsum_ite_eq, hs.tsum_prod] at h
  simpa only [pair, tsum_mul_left, W] using h

end GridStability.Mobius

