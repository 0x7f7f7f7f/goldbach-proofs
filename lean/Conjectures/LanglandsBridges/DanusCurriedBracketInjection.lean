import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

theorem Conjectures.LanglandsBridges.DanusCurriedBracketInjection : (by
  classical
  exact
    ∀ (k V G : Type) [Field k] [AddCommGroup V] [Module k V] [Group G]
      (ρ : Representation k G V) (b : V →ₗ[k] Module.End k V),
      (∀ U : Submodule k V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) →
      (∀ g x y, b (ρ g x) (ρ g y) = ρ g (b x y)) →
      (∃ x y, b x y ≠ 0) →
      ∃ r : Module.End k V →ₗ[k] V, (∀ x, r (b x) = x) ∧
        (∀ (f : Module.End k V), b.comp f = 0 → f = 0)) := by
  classical
  intro k V G _ _ _ _ ρ b hirr heq hne
  have hker_inv : ∀ g x, x ∈ LinearMap.ker b → ρ g x ∈ LinearMap.ker b := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext y
    have hy : y = ρ g (ρ g⁻¹ y) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    conv_lhs => rw [hy]
    rw [heq g x (ρ g⁻¹ y), hx, LinearMap.zero_apply, map_zero]
    rfl
  have hker_bot : LinearMap.ker b = ⊥ := by
    rcases hirr (LinearMap.ker b) hker_inv with hbot | htop
    · exact hbot
    · exfalso
      obtain ⟨x, y, hxy⟩ := hne
      have hx : x ∈ LinearMap.ker b := by rw [htop]; exact Submodule.mem_top
      rw [LinearMap.mem_ker] at hx
      apply hxy
      rw [hx]
      rfl
  obtain ⟨r, hr⟩ := b.exists_leftInverse_of_injective hker_bot
  have hrb : ∀ x : V, r (b x) = x := fun x => LinearMap.congr_fun hr x
  refine ⟨r, hrb, ?_⟩
  intro f hbf
  ext x
  have h0 : b (f x) = 0 := LinearMap.congr_fun hbf x
  rw [← hrb (f x), h0, map_zero]
  rfl
