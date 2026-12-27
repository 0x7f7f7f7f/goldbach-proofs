import Mathlib

theorem Conjectures.Bsd.TamagawaFinprodPosApi : (∀ (ι : Type) (α : ι → Type) [∀ v, Nonempty (α v)] [∀ v, Finite (α v)], (∀ᶠ v in Filter.cofinite, Nat.card (α v) = 1) → 1 ≤ finprod (fun v => Nat.card (α v)) ∧ ((finprod (fun v => Nat.card (α v)) : ℕ) : ℝ) ≠ 0 ∧ 0 < ((finprod (fun v => Nat.card (α v)) : ℕ) : ℝ)) := by
  intro ι α hne hf _
  have hn : 0 < finprod (fun v => Nat.card (α v)) :=
    Nat.pos_of_ne_zero (finprod_ne_zero (fun v => (Nat.card_pos (α := α v)).ne'))
  have hr : (0 : ℝ) < (finprod (fun v => Nat.card (α v)) : ℕ) := by exact_mod_cast hn
  exact ⟨hn, hr.ne', hr⟩
