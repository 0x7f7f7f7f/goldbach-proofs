import Mathlib

theorem Conjectures.Bsd.ShaCardPosApi : (∀ (G : Type) [AddCommGroup G] (S₁ S₂ : AddSubgroup G) [Finite ↥(S₁ ⊓ S₂)], 1 ≤ Nat.card ↥(S₁ ⊓ S₂) ∧ ((Nat.card ↥(S₁ ⊓ S₂) : ℕ) : ℝ) ≠ 0 ∧ 0 < ((Nat.card ↥(S₁ ⊓ S₂) : ℕ) : ℝ)) := by
  intro G _ S₁ S₂ _
  have h : 0 < Nat.card ↥(S₁ ⊓ S₂) := Finite.card_pos
  have hr : 0 < ((Nat.card ↥(S₁ ⊓ S₂) : ℕ) : ℝ) := by exact_mod_cast h
  exact ⟨h, hr.ne', hr⟩
