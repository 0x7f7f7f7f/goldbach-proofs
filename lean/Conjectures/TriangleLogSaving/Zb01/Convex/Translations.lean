import Conjectures.TriangleLogSaving.Zb01.Basic

open scoped ComplexConjugate

noncomputable section
namespace ZeroWindow.Atoms

variable {ι : Type} [Fintype ι]

def mode (y : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ j * phase y x

def sample (a t : ι → ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ i, (a i : ℂ) * (g (x + t i) + g (x + -t i))

/- The factor I^j makes reflection act by complex conjugation for both parities. -/
private theorem paired (y x : ℝ) (j : ℕ) :
    Complex.I ^ j * (mode y j x + mode y j (-x)) = 2 * (coord y j x : ℂ) := by
  have hp : conj (phase y x) = phase y (-x) := by
    simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      mul_neg, Complex.ofReal_neg, neg_mul]
  have hc : conj (Complex.I ^ j * (x : ℂ) ^ j * phase y x) =
      Complex.I ^ j * ((-x : ℝ) : ℂ) ^ j * phase y (-x) := by
    rw [map_mul, map_mul, map_pow, map_pow, Complex.conj_I, Complex.conj_ofReal, hp,
      Complex.ofReal_neg, ← mul_pow, ← mul_pow, neg_mul, mul_neg]
  unfold coord
  rw [Complex.re_eq_add_conj, hc, mul_add]
  unfold mode
  ring

private theorem paired_sum {a t : ι → ℝ} {y : ℝ} {j : ℕ}
    (h : (∑ i, a i * coord y j (t i)) = 0) :
    (∑ i, (a i : ℂ) * (mode y j (t i) + mode y j (-t i))) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero j Complex.I_ne_zero)
  rw [mul_zero]
  calc
    _ = 2 * ((∑ i, a i * coord y j (t i) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm, paired, Complex.ofReal_mul, mul_left_comm (a i : ℂ)]
    _ = 0 := by rw [h, Complex.ofReal_zero, mul_zero]

private theorem translated (y x u : ℝ) (j : ℕ) :
    mode y j (x + u) = ∑ k ∈ Finset.range (j + 1),
      ((j.choose k : ℂ) * mode y (j - k) x) * mode y k u := by
  have hp : phase y (x + u) = phase y x * phase y u := by
    simp only [phase, mul_add, Complex.ofReal_add, Complex.exp_add]
  unfold mode
  rw [hp, Complex.ofReal_add, add_comm (x : ℂ), add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- All lower orders are available, so a common translation of the symmetric
atoms preserves every required zero. This identity holds before integration. -/
theorem sample_zero {a t : ι → ℝ} {y : ℝ}
    (h : ∀ k : ℕ, k < mu y → (∑ i, a i * coord y k (t i)) = 0)
    {j : ℕ} (hj : j < mu y) (x : ℝ) : sample a t (mode y j) x = 0 := by
  unfold sample
  simp_rw [translated y x, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' : k < mu y := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hj
  calc
    _ = ((j.choose k : ℂ) * mode y (j - k) x) *
        (∑ i, (a i : ℂ) * (mode y k (t i) + mode y k (-t i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = 0 := by rw [paired_sum (h k hk'), mul_zero]

end ZeroWindow.Atoms
