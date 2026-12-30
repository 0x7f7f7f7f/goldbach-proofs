import Mathlib

theorem Conjectures.LanglandsBridges.DanusGradedStrictComap : (∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (F : ℕ → Submodule k V) (G : ℕ → Submodule k W) (f : V →ₗ[k] W),
    Monotone F → Monotone G → F 0 = ⊥ → G 0 = ⊥ → (∀ x, ∃ i, x ∈ F i) →
    (∀ i, F i ≤ (G i).comap f) →
    (∀ i x, x ∈ F (i+1) → f x ∈ G i → x ∈ F i) →
    Function.Injective f ∧ ∀ i, (G i).comap f = F i) := by
  intro k V W _ _ _ _ _ F G f hF hG hF0 hG0 exhaust preserve descend
  have pre (i : ℕ) : (G i).comap f = F i := by
    refine le_antisymm ?_ (preserve i)
    intro x hx
    change f x ∈ G i at hx
    obtain ⟨j, hj⟩ := exhaust x
    -- Descend until the source index is at most the target index.
    induction j with
    | zero => exact hF (Nat.zero_le i) hj
    | succ j ih =>
      by_cases h : i ≤ j
      · exact ih (descend j x hj (hG h hx))
      · exact hF (by omega : j + 1 ≤ i) hj
  refine ⟨LinearMap.ker_eq_bot.mp ?_, pre⟩
  have h := pre 0
  rw [hG0, hF0, Submodule.comap_bot] at h
  exact h
