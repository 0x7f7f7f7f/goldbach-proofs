import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Frequency
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitLaws

open MeasureTheory Finset

namespace P61
noncomputable section

theorem futureN_step (r : ℝ) (u : ℕ → Bool) (t l : ℕ) :
    futureN r u t (l + 1) = (1 - r) * bit (u t) + r * futureN r u (t + 1) l := by
  unfold futureN
  rw [sum_range_succ']
  simp only [Nat.add_zero, pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul]
  have h (j : ℕ) : t + (j + 1) = t + 1 + j := by omega
  simp only [← h]
  ring

namespace Base

variable (B : Base) {I : Type} [Fintype I]

def phase (w : ℕ → Bool) (z : ℝ) (t l : ℕ) (x y : ℝ) : ℂ :=
  e (x * state B.q w z t + y * futureN B.α⁻¹ w t l)

def avg (u : I → ℕ → Bool) (ρ : I → ℝ → ℝ) (t l : ℕ) (x y : ℝ) : ℂ :=
  ∑ i, ∫ z, ρ i z • B.phase (u i) z t l x y

def Stationary (u : I → ℕ → Bool) (ρ : I → ℝ → ℝ) (Q : ℕ) : Prop :=
  ∀ t l : ℕ, t + l ≤ Q → ∀ x y : ℝ, B.avg u ρ t l x y = B.avg u ρ 0 l x y

theorem phase_step (w : ℕ → Bool) (z : ℝ) (t l : ℕ) (x y : ℝ)
    (hint : ∃ m : ℤ, B.slope x y = m) :
    B.phase w z t (l + 1) x y = e (-x * ((1 + B.q) / B.q) / 2) *
      B.phase w z (t + 1) l (-x / B.q) (B.α⁻¹ * y) := by
  have hi : e (B.slope x y * bit (w t)) = 1 := by
    obtain ⟨m, hm⟩ := hint
    rw [hm]
    cases w t with
    | false => simpa [bit] using e_int 0
    | true => simpa [bit] using e_int m
  unfold phase
  rw [futureN_step, state, ← e_add, ← one_mul (e (-x * ((1 + B.q) / B.q) / 2 + _)),
    ← hi, ← e_add, slope]
  congr 1
  have hq := B.q_pos
  field_simp
  ring

theorem avg_step (u : I → ℕ → Bool) (ρ : I → ℝ → ℝ) (t l : ℕ) (x y : ℝ)
    (hint : ∃ m : ℤ, B.slope x y = m) :
    B.avg u ρ t (l + 1) x y = e (-x * ((1 + B.q) / B.q) / 2) *
      B.avg u ρ (t + 1) l (-x / B.q) (B.α⁻¹ * y) := by
  unfold avg
  simp only [B.phase_step _ _ _ _ _ _ hint, ← mul_smul_comm, integral_const_mul, mul_sum]

theorem avg_diag (u : I → ℕ → Bool) (ρ : I → ℝ → ℝ) (t l : ℕ) (k : ℤ) :
    B.avg u ρ t l k k = ∑ i, ∫ z, ρ i z • B.window (u i) z k t l := by
  simp only [avg, phase, window, mul_add]

variable {B} {u : I → ℕ → Bool} {ρ : I → ℝ → ℝ} {Q N L : ℕ} {η : ℝ}

theorem Stationary.shift (h : B.Stationary u ρ Q) : B.Shift (B.avg u ρ 0) Q := by
  intro l hl x y hint
  rw [B.avg_step u ρ 0 l x y hint, h _ _ (by omega), norm_mul, norm_e, one_mul]

theorem Stationary.small (h : B.Stationary u ρ Q) (hQ : L + N ≤ Q)
    (hs : ∀ i ∈ B.freqSet N, ‖B.avg u ρ 0 L (B.lam i) (B.mu i)‖ ≤ η)
    (k : ℤ) (hk : k ≠ 0) (hkn : k.natAbs ≤ N) (t : ℕ) (ht : t + (L + B.depth k) ≤ Q) :
    ‖∑ i, ∫ z, ρ i z • B.window (u i) z k t (L + B.depth k)‖ ≤ η := by
  rw [← B.avg_diag, h _ _ ht]
  exact B.reduce_bound h.shift hQ hs k hk hkn

def ReducedLaws (B : Base) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ η : ℝ, 0 < η →
    ∃ L : ℕ, B.α⁻¹ ^ L ≤ η ∧
      ∀ Q : ℕ, L + N ≤ Q → ∃ (I : Type) (_ : Fintype I) (u : I → ℕ → Bool)
        (ρ : I → ℝ → ℝ), (∀ i z, 0 ≤ ρ i z) ∧
          (∀ i z, ρ i z ≠ 0 → |z| ≤ 7) ∧ (∀ i, Integrable (ρ i)) ∧
          (∑ i, ∫ z, ρ i z) = 1 ∧ B.Stationary u ρ Q ∧
          ∀ i ∈ B.freqSet N, ‖B.avg u ρ 0 L (B.lam i) (B.mu i)‖ ≤ η

theorem ReducedLaws.finiteLaws (h : B.ReducedLaws) : B.FiniteLaws := by
  intro N hN η hη
  obtain ⟨L, hL, hw⟩ := h N hN η hη
  refine ⟨fun k => L + B.depth k, L + N, ?_, ?_⟩
  · intro k _ hkn
    exact ⟨Nat.add_le_add_left ((B.depth_le k).trans hkn) _,
      (pow_le_pow_of_le_one B.r_pos.le B.r_lt_one.le (Nat.le_add_right L _)).trans hL⟩
  · intro Q hQ
    obtain ⟨I, inst, u, ρ, hρ, hb, hi, hm, hst, hs⟩ := hw Q hQ
    exact ⟨I, inst, u, ρ, hρ, hb, hi, hm,
      fun k hk hkn t _ ht => hst.small hQ hs k hk hkn t ht⟩

end Base
end
end P61
