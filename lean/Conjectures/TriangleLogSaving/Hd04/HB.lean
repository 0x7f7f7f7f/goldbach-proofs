import Conjectures.TriangleLogSaving.Hd04.HBMass

open Finset
namespace HD04.HB

/-- A single budget bounds every choice of the two primes in the short interval. -/
theorem budget (K : ℝ) (hK : 1 ≤ K) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (Y d : ℕ), 2 ≤ Y → 1 ≤ Real.log Y → 0 < d → d ≤ Y^126 →
      ∃ B : Profile → ℝ, (∀ h ∈ box Y, 0 ≤ B h) ∧
        (∑ h ∈ box Y, B h) ≤ Q * (Y:ℝ)^4000 / (d:ℝ)^2 ∧
        ∀ (m a b c e t s : ℕ), (m,a,b,c,e) ∈ box Y → t.Prime → s.Prime →
          d < 2*t → d < 2*s →
          K * FourSieve.W m * FourSieve.W (t*a*(s*b)*c*e) * (Y:ℝ)^2000 /
            (((t*a*(s*b)*c*e:ℕ):ℝ) * (Real.log Y)^4) + K * (Y:ℝ)^16 ≤ B (m,a,b,c,e) := by
  have hmain : 0 ≤ mainConst K := by
    have hk := zero_le_one.trans hK
    have hc := zero_le_one.trans FourSieve.one_le_C
    unfold mainConst
    positivity
  refine ⟨mainConst K + 10*K, by linarith, ?_⟩
  intro Y d hy hl hd hu
  refine ⟨cost K Y d, fun h _ => cost_nonneg hK Y d h, ?_, cost_bound hK hd⟩
  unfold cost
  rw [sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [add_mul, add_div]
  have h := add_le_add (main_sum hK Y d hl hd) (error_sum hK Y d hy hd hu)
  exact h

end HD04.HB
