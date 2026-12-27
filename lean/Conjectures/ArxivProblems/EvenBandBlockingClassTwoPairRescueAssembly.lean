import Mathlib
import Conjectures.ArxivProblems.EvenBandBlockingApPairExactAlphaSkeleton

theorem Conjectures.ArxivProblems.EvenBandBlockingClassTwoPairRescueAssembly : (∀ B : ℕ, ∀ E L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ A : ℕ → Finset ℕ, E ⊆ Finset.Icc 2 B → (∀ b ∈ E, b % 5 = 2) → (∀ ℓ ∈ L, 0 < m ℓ) → (∀ ℓ ∈ L, 3 ^ m ℓ ≡ 1 [MOD ℓ]) → (∀ ℓ ∈ L, ∀ x y : ℕ, x < m ℓ → y < m ℓ → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) → (∀ ℓ ∈ L, ∀ b d : ℕ, b % 5 = 2 → d % 5 = 2 → (1 + 3 ^ b + 3 ^ d) % ℓ = 0 → b % m ℓ ∈ A ℓ) → (E ×ˢ E).card ≤ ((E ×ˢ E).filter (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card + ∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 ∧ ((∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2) < (E ×ˢ E).card → ∃ b ∈ E, ∃ d ∈ E, ∀ ℓ ∈ L, (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0)) := by
  classical
  intro B E L m A hE hβ hm hp hi hA
  let P (l x y : ℕ) := y < m l ∧ ∃ b ∈ E, ∃ d ∈ E, b % m l = x ∧ d % m l = y ∧
    (1 + 3^b + 3^d) % l = 0
  let f (l x : ℕ) := if h : ∃ y, P l x y then h.choose else m l
  have hf (l : ℕ) (hl : l ∈ L) (b : ℕ) (_hb : b ∈ E) (d : ℕ) (_hd : d ∈ E)
      (he : d % m l = f l (b % m l)) : b % m l ∈ A l := by
    unfold f at he
    split at he
    · next h =>
      obtain ⟨_, b', hb', d', hd', hbb, _, hz⟩ := h.choose_spec
      rw [← hbb]
      exact hA l hl b' d' (hβ b' hb') (hβ d' hd') hz
    · exact False.elim ((Nat.mod_lt d (hm l hl)).ne he)
  have hk (l : ℕ) (hl : l ∈ L) (b : ℕ) (hb : b ∈ E) (d : ℕ) (hd : d ∈ E)
      (hz : (1 + 3^b + 3^d) % l = 0) : d % m l = f l (b % m l) := by
    have he : ∃ y, P l (b % m l) y := ⟨d % m l, Nat.mod_lt d (hm l hl), b, hb, d, hd, rfl, rfl, hz⟩
    unfold f
    rw [dif_pos he]
    obtain ⟨hlt, b', hb', d', hd', hbb, hdd, hz'⟩ := he.choose_spec
    have per (n : ℕ) : 3^n ≡ 3^(n % m l) [MOD l] := by
      calc
        3^n = 3^(n % m l) * (3^m l)^(n / m l) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ ≡ 3^(n % m l) * 1^(n / m l) [MOD l] := ((hp l hl).pow _).mul_left _
        _ = _ := by simp
    have hbb' : 3^b ≡ 3^b' [MOD l] := (per b).trans (by rw [← hbb]; exact (per b').symm)
    have hd'': 3^d ≡ 3^d' [MOD l] := (hbb'.add_left 1).add_left_cancel (hz.trans hz'.symm)
    apply hi l hl _ _ (Nat.mod_lt d (hm l hl)) hlt
    rw [← hdd]
    exact (per d).symm.trans (hd''.trans (per d'))
  obtain ⟨hc, hx⟩ := Conjectures.ArxivProblems.EvenBandBlockingApPairExactAlphaSkeleton
    B 5 2 E L m f A (by decide) hE hβ hm hf
  constructor
  · refine hc.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)
    intro p hp'
    obtain ⟨hmem, hg⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨hmem, fun l hl hz => hg l hl (hk l hl _ hb _ hd hz)⟩
  · intro h
    obtain ⟨b, hb, d, hd, hg⟩ := hx h
    exact ⟨b, hb, d, hd, fun l hl hz => hg l hl (hk l hl _ hb _ hd hz)⟩
