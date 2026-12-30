import Mathlib

theorem Conjectures.LanglandsBridges.DanusWildExtensionAction : (by
  classical
  exact
    ∀ (k V G : Type) [Field k] [AddCommGroup V] [Module k V] [Group G]
      (ρ : Representation k G V) (U : Submodule k V),
      (∀ g, ∃ n : ℕ, (n : k) ≠ 0 ∧ g^n = 1) →
      (∀ g v, v ∈ U → ρ g v = v) →
      (∀ g v, ρ g v - v ∈ U) →
      ∀ g, ρ g = 1) := by
  intro k V G _ _ _ _ ρ U htors _hfix _hdiff
  obtain ⟨n, hn, hpow⟩ := htors 0
  cases n with
  | zero =>
    exact (hn (by simp)).elim
  | succ n =>
    simp at hpow
