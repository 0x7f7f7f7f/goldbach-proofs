import Mathlib

theorem Conjectures.ArxivProblems.EvenBandDigitOnePoolElevenClassPair : (∀ B N β γ : ℕ, β < 5 → γ < 5 → (¬ ((β = 0 ∧ γ = 2) ∨ (β = 2 ∧ γ = 0) ∨ (β = 3 ∧ γ = 3)) → (∀ b ∈ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β), ∀ d ∈ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = γ), (1 + 3 ^ b + 3 ^ d) % 11 ≠ 0) ∧ (((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β) ×ˢ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = γ)).filter (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % 11 ≠ 0)).card = ((Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β) ×ˢ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = γ)).card) ∧ (((β = 0 ∧ γ = 2) ∨ (β = 2 ∧ γ = 0) ∨ (β = 3 ∧ γ = 3)) → ∀ b ∈ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β), ∀ d ∈ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = γ), (1 + 3 ^ b + 3 ^ d) % 11 = 0)) := by
  have hper : ∀ x : ℕ, 3 ^ x ≡ 3 ^ (x % 5) [MOD 11] := by
    intro x
    have hdecomp : 3 ^ x = (3 ^ 5) ^ (x / 5) * 3 ^ (x % 5) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have h := Nat.div_add_mod x 5
      omega
    rw [hdecomp]
    calc (3 ^ 5) ^ (x / 5) * 3 ^ (x % 5)
        ≡ 1 ^ (x / 5) * 3 ^ (x % 5) [MOD 11] :=
          Nat.ModEq.mul (Nat.ModEq.pow (x / 5) (by decide)) (Nat.ModEq.refl _)
      _ = 3 ^ (x % 5) := by simp
  have hkey : ∀ b d : ℕ, (1 + 3 ^ b + 3 ^ d) % 11
      = (1 + 3 ^ (b % 5) + 3 ^ (d % 5)) % 11 := by
    intro b d
    have hcong : 1 + 3 ^ b + 3 ^ d ≡ 1 + 3 ^ (b % 5) + 3 ^ (d % 5) [MOD 11] :=
      Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.refl 1) (hper b)) (hper d)
    exact hcong
  intro B N β γ hβ hγ
  constructor
  · intro hallowed
    have hpair : ∀ b ∈ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = β),
        ∀ d ∈ (Finset.Icc 2 B).filter (fun b => (N / 3 ^ b) % 3 = 1 ∧ b % 5 = γ),
        (1 + 3 ^ b + 3 ^ d) % 11 ≠ 0 := by
      intro b hb d hd
      simp only [Finset.mem_filter] at hb hd
      rw [hkey b d, hb.2.2, hd.2.2]
      interval_cases β <;> interval_cases γ <;> (try norm_num at hallowed) <;> norm_num
    refine ⟨hpair, ?_⟩
    rw [Finset.filter_true_of_mem]
    intro p hp
    rw [Finset.mem_product] at hp
    exact hpair p.1 hp.1 p.2 hp.2
  · intro hforbidden b hb d hd
    simp only [Finset.mem_filter] at hb hd
    rw [hkey b d, hb.2.2, hd.2.2]
    rcases hforbidden with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
