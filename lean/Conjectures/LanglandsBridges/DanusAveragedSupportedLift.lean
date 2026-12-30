import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.BigOperators.Module

theorem Conjectures.LanglandsBridges.DanusAveragedSupportedLift : (by
  classical
  exact
    ∀ (k G V W : Type) [Field k] [CharZero k] [Group G] [Fintype G]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (ρ : Representation k G V) (τ : Representation k G W)
      (π : V →ₗ[k] W) (Q : List (Module.End k V)) (P : Module.End k W)
      (B : Submodule k V),
      (∀ g, π.comp (ρ g) = (τ g).comp π) →
      (∀ g, Commute (τ g) P ∧ ∀ x ∈ B, ρ g x ∈ B) →
      π.comp Q.prod = P.comp π → (∀ x ∈ B, Q.prod x = 0) →
      let A := (Fintype.card G : k)⁻¹ • ∑ g, ρ g * Q.prod * ρ g⁻¹
      (∀ g, Commute (ρ g) A) ∧ π.comp A = P.comp π ∧ B ≤ LinearMap.ker A) := by
  classical
  intro k G V W _ _ _ _ _ _ _ _ ρ τ π Q P B equiv stable lift kill A
  have eqv (g : G) (x : V) : π (ρ g x) = τ g (π x) :=
    LinearMap.congr_fun (equiv g) x
  have up (x : V) : π (Q.prod x) = P (π x) :=
    LinearMap.congr_fun lift x
  have act (g : G) (x : V) : π ((ρ g * Q.prod * ρ g⁻¹) x) = P (π x) := by
    change π (ρ g (Q.prod (ρ g⁻¹ x))) = _
    rw [eqv,up,eqv]
    have c : τ g (P (τ g⁻¹ (π x))) = P (τ g (τ g⁻¹ (π x))) :=
      LinearMap.congr_fun (stable g).1.eq _
    rw [c]
    change P ((τ g * τ g⁻¹) (π x)) = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro g
    unfold Commute SemiconjBy A
    rw [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]
    congr 1
    refine Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun i => ?_
    have gg : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    simp only [mul_inv_rev,map_mul,mul_assoc,gg,mul_one]
  · ext x
    simp only [A,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,act,
      Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  intro x hx
  rw [LinearMap.mem_ker]
  simp only [A,LinearMap.smul_apply,LinearMap.sum_apply,mul_apply_eq_comp]
  simp [fun g => kill (ρ g x) ((stable g).2 x hx)]
