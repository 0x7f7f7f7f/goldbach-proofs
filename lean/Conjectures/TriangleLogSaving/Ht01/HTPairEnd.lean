import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTLiftSpec

open Finset
open scoped Classical

/-! The central bounded layer has no residual when the exponent is not a power of two. -/
namespace HT01.Lift

open Finset

private theorem power_of_four_gap {p : ℕ} (he : (p + 4) &&& p = 0) :
    ∃ k : ℕ, p + 4 = 2^k := by
  -- The low two bits agree, so they must vanish. The quotients are consecutive.
  have hm : ((p + 4) &&& p) % 2^2 = 0 := by simp [he]
  rw [Nat.and_mod_two_pow, show (p + 4) % 2^2 = p % 2^2 by omega, Nat.and_self] at hm
  have hd : ((p + 4) / 2^2) &&& (p / 2^2) = 0 := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_and_distrib, he]
    simp
  have hp : ((p + 4) / 4).isPowerOfTwo := by
    rw [← Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega),
      show (p + 4) / 4 - 1 = p / 4 by omega]
    exact hd
  obtain ⟨k, hk⟩ := hp
  refine ⟨k + 2, ?_⟩
  rw [pow_add]
  omega

theorem pairing_of_not_power (h : Paired 4) {p : ℕ} (hp : 7 ≤ p)
    (hne : ∀ k : ℕ, p+4 ≠ 2^k) : ∃ B S₀ S₁ : Words, Pairing p B S₀ S₁ := by
  have hc : (p+4) &&& p ≠ 0 := by
    intro he
    obtain ⟨k, hk⟩ := power_of_four_gap he
    exact hne k hk
  have hb : pool 4 (2*p) p = belt p := by
    ext x
    simp only [pool, level, belt, mem_filter, mem_range]
    omega
  have hs := h.1 (p+4) p (.inr ⟨rfl, by omega, by omega⟩)
  unfold P at hs
  dsimp only at hs
  rw [ite_eq_right hc, show p+4+p-4 = 2*p by omega,
    show ((p+4 : ℕ) : ℤ) - (4 : ℕ) = p by omega, hb] at hs
  obtain ⟨B, C, hd, hz⟩ := hs
  refine ⟨B, C false, C true, ?_, hd.separate, ?_, hz false false, hz true false⟩
  · intro x hx
    have hu := hd.holes hx
    simp only [level, mem_filter, mem_range] at hu
    omega
  · simpa only [sdiff_empty] using hd.cover

theorem pairing_of_odd (h : Paired 4) {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) :
    ∃ B S₀ S₁ : Words, Pairing p B S₀ S₁ := by
  apply pairing_of_not_power h hp
  rintro (_ | k) hk
  · rw [pow_zero] at hk
    omega
  · obtain ⟨r, hr⟩ := ho
    rw [pow_succ] at hk
    omega

end HT01.Lift
