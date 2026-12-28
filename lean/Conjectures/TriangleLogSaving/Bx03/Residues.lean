import Mathlib

open scoped Classical

namespace BX

private theorem square_iff (a p : ℕ) [NeZero p] :
    (∃ x : ℕ, x < p ∧ (x*x) % p = a % p) ↔ IsSquare (a : ZMod p) := by
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨x, ?_⟩
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    exact hx.symm
  · rintro ⟨x, hx⟩
    refine ⟨x.val, x.val_lt, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hx.symm

private theorem mod_three (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p % 3 ≠ 0 := by
  intro he
  have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
  omega

private theorem three_iff (q : ℕ) [Fact q.Prime] (hs : q ≠ 3) (ho : q % 2 = 1) :
    IsSquare ((3 : ℕ) : ZMod q) ↔ (q % 4 = 1 ↔ q % 3 = 1) := by
  have h3 := mod_three q Fact.out hs
  have hc : IsSquare (q : ZMod 3) ↔ q % 3 = 1 := by
    rw [← square_iff]
    constructor
    · rintro ⟨x, hx, he⟩
      interval_cases x <;> norm_num at he <;> omega
    · intro he
      exact ⟨1, by decide, by omega⟩
  by_cases h : q % 4 = 1
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h (by decide : 3 ≠ 2), hc]
    simp [h]
  · have hh : q % 4 = 3 := by omega
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hh (by decide : 3 % 4 = 3) hs, hc]
    simp [h]

theorem residues (bit : ℕ → ℕ → ℕ)
    (hb : ∀ a q, bit a q = if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1)
    (n q : ℕ) (hn : 4 ≤ n) (hm : n % 24 = 2) (hq : q < n)
    (ht : n < 2*q) (hp : Nat.Prime q) (hq' : Odd q)
    (hp' : Nat.Prime (n-q)) (ho : Odd (n-q)) :
    (bit 2 (n-q) + (bit 2 q + bit 3 q)) % 2 = if n-q = 3 then 1 else 0 := by
  let : Fact q.Prime := ⟨hp⟩
  let : Fact (n-q).Prime := ⟨hp'⟩
  have hqo := Nat.odd_iff.mp hq'
  have hpo := Nat.odd_iff.mp ho
  have hs : q ≠ 3 := by
    have hlarge : 26 ≤ n := (show ∀ m : ℕ, 4 ≤ m → m % 24 = 2 → 26 ≤ m by omega) n hn hm
    omega
  have h3 := mod_three q hp hs
  have hr : n-q = 3 ∨ q % 3 = 1 := by
    by_cases he : n-q = 3
    · exact Or.inl he
    · have := mod_three (n-q) hp' he
      omega
  simp only [hb, square_iff, Nat.cast_two,
    ZMod.exists_sq_eq_two_iff (by omega : n-q ≠ 2),
    ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2), three_iff q hs hqo]
  split_ifs <;> omega

end BX
