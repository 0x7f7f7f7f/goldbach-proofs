import Mathlib

theorem Conjectures.GeneralizedRamanujan.AutomorphicEvaluation : (by
  classical
  exact ∀ (A V : Type) [Group A] [AddCommGroup V] [Module ℂ V] (Γ : Subgroup A)
    (π : A →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ), e ≠ 0 →
    (∀ γ ∈ Γ, ∀ x, e (π γ x) = e x) →
    (∀ S : Submodule ℂ V, (∀ a x, x ∈ S → π a x ∈ S) → S = ⊥ ∨ S = ⊤) →
    ∃ T : V →ₗ[ℂ] ((A ⧸ Γ) → ℂ), Function.Injective T ∧
      (∀ x (a : A), T x ↑a = e (π a⁻¹ x)) ∧
      ∀ a x q, T (π a x) q = T x (a⁻¹ • q)) := by
  intro A V _ _ _ Γ π e he hinv hirr
  let F : (A ⧸ Γ) → V →ₗ[ℂ] ℂ := Quotient.lift (fun a : A => e.comp (π a⁻¹)) (by
    intro a b h
    have hh : (↑a : A ⧸ Γ) = ↑b := Quotient.sound h
    have hg : a⁻¹ * b ∈ Γ := QuotientGroup.eq.mp hh
    ext x
    change e (π a⁻¹ x) = e (π b⁻¹ x)
    rw [← hinv (a⁻¹ * b) hg (π b⁻¹ x), ← mul_apply_eq_comp, ← map_mul]
    simp)
  let T : V →ₗ[ℂ] ((A ⧸ Γ) → ℂ) := LinearMap.pi F
  have hval : ∀ x (a : A), T x ↑a = e (π a⁻¹ x) := fun _ _ => rfl
  have heq : ∀ a x q, T (π a x) q = T x (a⁻¹ • q) := by
    intro a x q
    induction q using Quotient.inductionOn with
    | _ b =>
      change e (π b⁻¹ (π a x)) = e (π (a⁻¹ * b)⁻¹ x)
      rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
  refine ⟨T, LinearMap.ker_eq_bot.mp ?_, hval, heq⟩
  have stable : ∀ a x, x ∈ LinearMap.ker T → π a x ∈ LinearMap.ker T := by
    intro a x hx
    change T x = 0 at hx
    change T (π a x) = 0
    funext q
    rw [heq, hx]
    rfl
  apply (hirr _ stable).resolve_right
  intro ht
  apply he
  ext x
  have hx : T x = 0 := LinearMap.mem_ker.mp (by rw [ht]; trivial)
  simpa [hval] using congrFun hx (↑(1 : A) : A ⧸ Γ)
