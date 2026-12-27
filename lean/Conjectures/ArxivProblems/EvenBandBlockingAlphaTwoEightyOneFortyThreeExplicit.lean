import Mathlib


set_option maxHeartbeats 400000 in

theorem Conjectures.ArxivProblems.EvenBandBlockingAlphaTwoEightyOneFortyThreeExplicit : ((∀ b d : ℕ, b % 5 = 2 → d % 5 = 2 → (1 + 3 ^ b + 3 ^ d) % 281 = 0 → b % 280 ∈ ({52, 57, 77, 107, 122, 142, 157, 167, 177, 182, 192, 242, 272, 277} : Finset ℕ)) ∧ ({52, 57, 77, 107, 122, 142, 157, 167, 177, 182, 192, 242, 272, 277} : Finset ℕ).card = 14 ∧ (∀ b d : ℕ, (1 + 3 ^ b + 3 ^ d) % 43 = 0 → b % 42 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41} : Finset ℕ)) ∧ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41} : Finset ℕ).card = 41) := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · intro b d hb hd h
    have per (x : ℕ) : 3 ^ x % 281 = 3 ^ (x % 280) % 281 := by
      have e : 3 ^ 280 ≡ 1 [MOD 281] := by decide
      have r := (Nat.ModEq.refl (n := 281) (3 ^ (x % 280))).mul (e.pow (x / 280))
      rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at r
      exact r
    have test : ∀ x y : Fin 56, (1 + 3 ^ (5*x.val+2) + 3 ^ (5*y.val+2)) % 281 = 0 → 5*x.val+2 ∈ ({52, 57, 77, 107, 122, 142, 157, 167, 177, 182, 192, 242, 272, 277} : Finset ℕ) := by decide +kernel
    have t := test ⟨b % 280 / 5, by omega⟩ ⟨d % 280 / 5, by omega⟩
    dsimp only at t
    rw [show 5*(b % 280 / 5)+2 = b % 280 by omega, show 5*(d % 280 / 5)+2 = d % 280 by omega] at t
    apply t
    rw [Nat.add_mod, Nat.add_mod 1, per b, per d] at h
    rwa [Nat.add_mod, Nat.add_mod 1]
  · intro b d h
    have per (x : ℕ) : 3 ^ x % 43 = 3 ^ (x % 42) % 43 := by
      have e : 3 ^ 42 ≡ 1 [MOD 43] := by decide
      have r := (Nat.ModEq.refl (n := 43) (3 ^ (x % 42))).mul (e.pow (x / 42))
      rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at r
      exact r
    have test : ∀ x y : Fin 42, (1 + 3 ^ x.val + 3 ^ y.val) % 43 = 0 → x.val ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41} : Finset ℕ) := by decide +kernel
    apply test ⟨b % 42, Nat.mod_lt _ (by decide)⟩ ⟨d % 42, Nat.mod_lt _ (by decide)⟩
    change (1 + 3 ^ (b % 42) + 3 ^ (d % 42)) % 43 = 0
    rw [Nat.add_mod, Nat.add_mod 1, per b, per d] at h
    rwa [Nat.add_mod, Nat.add_mod 1]
