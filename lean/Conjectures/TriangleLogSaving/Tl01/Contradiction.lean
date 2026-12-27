import Mathlib
import Conjectures.TriangleLogSaving.Tl01.Sign

namespace TLS01

theorem oddcycle (m : ℕ) (hm : 5 ≤ m) (ho : m % 2 = 1) (U : ℕ → ℕ → ℂ)
    (hn : ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ m → i ≠ j → ‖U i j‖ = 1)
    (he : ∀ i, 1 ≤ i → i < m → |(U i (i+1)).re - 1/2| < 1/100)
    (hw : |(U m 1).re - 1/2| < 1/100)
    (hd : ∀ i, 1 ≤ i → i+2 ≤ m → |(U (i+2) i).re| < 1/100)
    (hd1 : |(U 2 m).re| < 1/100)
    (hd2 : |(U 1 (m-1)).re| < 1/100)
    (ht : ∀ i, 1 ≤ i → i+2 ≤ m →
      |(U i (i+1) * U (i+1) (i+2) * U (i+2) i).re| < 1/100)
    (ht1 : |(U m 1 * U 1 2 * U 2 m).re| < 1/100)
    (ht2 : |(U (m-1) m * U m 1 * U 1 (m-1)).re| < 1/100) : False := by
  let P (i : ℕ) := 0 < (U i (i+1)).im
  have step (i : ℕ) (hi : 1 ≤ i) (hj : i + 2 ≤ m) : P i ↔ ¬ P (i+1) := by
    exact opposite (U i (i+1)) (U (i+1) (i+2)) (U (i+2) i)
      (by apply hn <;> omega) (by apply hn <;> omega) (by apply hn <;> omega)
      (he i hi (by omega)) (he (i+1) (by omega) (by omega)) (hd i hi hj) (ht i hi hj)
  have pair (k : ℕ) (hk : 2*k+1 < m) : P (2*k+1) ↔ P 1 := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2*k+1+1)+1 by omega]
      have h := step (2*k+1) (by omega) (by omega)
      rw [step (2*k+1+1) (by omega) (by omega), not_not] at h
      exact h.symm.trans (ih (by omega))
  have h₁ : 0 < (U m 1).im ↔ ¬ P 1 :=
    opposite (U m 1) (U 1 2) (U 2 m)
      (by apply hn <;> omega) (by apply hn <;> omega) (by apply hn <;> omega)
      hw (he 1 (by omega) (by omega)) hd1 ht1
  have h₂ : P (m-1) ↔ ¬ 0 < (U m 1).im := by
    have h := he (m-1) (by omega) (by omega)
    unfold P
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at h ⊢
    exact opposite (U (m-1) m) (U m 1) (U 1 (m-1))
      (by apply hn <;> omega) (by apply hn <;> omega) (by apply hn <;> omega)
      h hw hd2 ht2
  have h₃ := pair ((m-3)/2) (by omega)
  rw [show 2 * ((m-3)/2)+1 = m-2 by omega] at h₃
  have h₄ := step (m-2) (by omega) (by omega)
  rw [show m-2+1 = m-1 by omega, h₂, h₁] at h₄
  exact iff_not_self (h₃.symm.trans (by simpa only [not_not] using h₄))

end TLS01
