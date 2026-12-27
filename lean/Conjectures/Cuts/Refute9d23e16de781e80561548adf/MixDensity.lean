import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitStationaryDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Finset ComplexConjugate

namespace P61
noncomputable section

def barFreq (i : ℕ × ℤ) : ℕ × ℤ := (i.1, -i.2)

@[simp] theorem barFreq_barFreq (i : ℕ × ℤ) : barFreq (barFreq i) = i := by
  simp [barFreq]

def mixDensity (a b : ℝ) (ρ σ : WordDensity) : WordDensity :=
  fun n w x => a * ρ n w x + b * σ n w x

namespace Base

variable {B : Base} {ρ σ : WordDensity} {Q L : ℕ} {a b : ℝ}

theorem Consistent.mix (h : B.Consistent ρ Q) (g : B.Consistent σ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    B.Consistent (mixDensity a b ρ σ) Q where
  nonneg n hn w z := add_nonneg (mul_nonneg ha (h.nonneg n hn w z))
    (mul_nonneg hb (g.nonneg n hn w z))
  integrable n hn w := ((h.integrable n hn w).const_mul a).add ((g.integrable n hn w).const_mul b)
  bounded z hz := by
    by_contra hf
    have h₀ := not_imp_comm.mp (h.bounded z) hf
    have h₁ := not_imp_comm.mp (g.bounded z) hf
    exact hz (by rw [mixDensity, h₀, h₁, mul_zero, mul_zero, add_zero])
  mass := by
    unfold mixDensity
    rw [integral_add ((h.integrable 0 (Nat.zero_le Q) default).const_mul a)
      ((g.integrable 0 (Nat.zero_le Q) default).const_mul b), integral_const_mul,
      integral_const_mul, h.mass, g.mass, mul_one, mul_one, hab]
  right n hn w z := by
    simp only [mixDensity, sum_add_distrib, ← mul_sum, h.right n hn, g.right n hn]
  left n hn w z := by
    simp only [mixDensity, sum_add_distrib, ← mul_sum, h.left n hn, g.left n hn]
    ring

def coeff (B : Base) (ρ : WordDensity) (L : ℕ) (i : ℕ × ℤ) : ℂ :=
  B.avg Word.read (ρ L) 0 L (B.lam i) (B.mu i)

theorem coeff_mix (h : B.Consistent ρ Q) (g : B.Consistent σ Q)
    (hL : L ≤ Q) (a b : ℝ) (i : ℕ × ℤ) :
    B.coeff (mixDensity a b ρ σ) L i = a • B.coeff ρ L i + b • B.coeff σ L i := by
  unfold coeff avg
  rw [Finset.smul_sum, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  let f := fun z => B.phase (Word.read w) z 0 L (B.lam i) (B.mu i)
  have h₀ := B.integrable_phase (Word.read w) 0 L (B.lam i) (B.mu i) (h.integrable L hL w)
  have h₁ := B.integrable_phase (Word.read w) 0 L (B.lam i) (B.mu i) (g.integrable L hL w)
  simp only [mixDensity, add_smul, mul_smul]
  rw [← integral_smul, ← integral_smul]
  exact integral_add (f := fun z => a • ρ L w z • f z) (g := fun z => b • σ L w z • f z)
    (h₀.smul a) (h₁.smul b)

theorem coeff_bar (B : Base) (ρ : WordDensity) (L : ℕ) (i : ℕ × ℤ) :
    B.coeff ρ L (barFreq i) = conj (B.coeff ρ L i) := by
  have he (x : ℝ) : e (-x) = conj (e x) := by
    rw [e, e, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  have hp (w : ℕ → Bool) (z : ℝ) :
      B.phase w z 0 L (B.lam (barFreq i)) (B.mu (barFreq i)) =
        conj (B.phase w z 0 L (B.lam i) (B.mu i)) := by
    simp only [phase, lam, mu, barFreq, Int.cast_neg, mul_neg, neg_mul, ← neg_add, he]
  simp only [coeff, avg, hp, map_sum, ← integral_conj, RCLike.conj_smul]

end Base
end
end P61
