import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTConsecutive
import Conjectures.TriangleLogSaving.Ht01.HTPower

open Finset
open scoped Classical

/-! The protected-point induction when B is two or A is a power of two. -/
namespace HT01.Lift
open Finset BinaryTiles

private theorem power_pool {h z δ : ℕ} (hz : z+2 < h+δ) :
    pool δ (h+z+2) ((h : ℤ)+1) =
      merge (merge (pool δ (h+z) ((h : ℤ)+1)) (pool δ (h+z) h))
        (merge (pool δ (h+z) h) (pool δ (h+z) ((h : ℤ)-1))) := by
  rw [pool_step (by omega), add_sub_cancel_right, pool_step (by omega), add_sub_cancel_right, pool_step (n := h+z) (a := (h : ℤ)) (by omega)]

/-- The two skipped low digits leave the auxiliary problem at B-2, the
main problem there, and an exposed pair from the strictly shorter runs. -/
theorem G_power {δ A B : ℕ} (hd : GDomain δ A B) (hb : 0 < B)
    (hk : B = 2 ∨ ∃ k : ℕ, A = 2^k)
    (main : ∀ a b, PDomain δ a b → a+b < A+B → P δ a b)
    (aux : ∀ a b, GDomain δ a b → a+b < A+B → G δ a b) : G δ A B := by
  obtain ⟨d, lt, ea, eb, _⟩ := hd
  unfold PDomain at d
  have ma := even_iff_two_dvd.mp ea
  have mb := even_iff_two_dvd.mp eb
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ B by omega)
  have base : (δ = 0 ∧ 2 ≤ A) ∨ (δ = 4 ∧ 12 ≤ A) := by omega
  have small : PDomain δ A z := by unfold PDomain; omega
  have width : A+z-δ = A-δ+z := by omega
  have width' : A+(z+2)-δ = A-δ+z+2 := by omega
  have rank : (A : ℤ)-δ = ↑(A-δ : ℕ) := by omega
  have htwo : 2 ≤ A-δ := by omega
  have gap : z+2 < A-δ+δ := by omega
  have power : z = 0 ∨ ∃ k : ℕ, A = 2^k := hk.imp_left (by omega)
  have sep : A &&& z = 0 := by
    rcases power with rfl | ⟨k, h⟩
    · simp
    · exact power_and_low h (by omega)
  have valid : GDomain δ A z :=
    ⟨small, by omega, ea, even_iff_two_dvd.mpr (by omega), sep⟩
  have w : word (A+z-δ) A z = 2^z * onesWord (A-δ) := by
    rcases power with rfl | ⟨k, h⟩
    · simp [word_zero]
    · exact word_power (by omega) h (by omega)
  have w' : word (A+(z+2)-δ) A (z+2) = 2^(z+2) * onesWord (A-δ) := by
    rcases power with rfl | ⟨k, h⟩
    · exact word_two (by omega) ea
    · exact word_power (by omega) h lt
  have ih (s : ℕ) (hs : 1 ≤ s) (hz : s ≤ z) : P δ (A-2) (s+1) := by
    refine main (A-2) (s+1) ?_ (by omega)
    unfold PDomain
    rcases power with h | ⟨k, h⟩
    · omega
    rcases d with h₀ | h₄
    · omega
    have hk4 : 4 ≤ k := by
      by_contra! hlt
      interval_cases k <;> norm_num at h <;> omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
    omega
  have h₀ := aux A z valid (by omega)
  have h₁ := main A z small (by omega)
  have h₃ := expose_run base ea lt power ih
  simp only [G, w] at h₀
  simp only [P, sep, ite_true, w] at h₁
  rw [width, rank] at h₀ h₁
  rw [rank] at h₃
  have result := power_step (z := z) htwo h₀ h₁ h₃
  simp only [G, w']
  rw [width', rank, power_pool gap]
  exact result

end HT01.Lift
