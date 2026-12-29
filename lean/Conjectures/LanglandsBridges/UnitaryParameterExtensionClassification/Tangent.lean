import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical Matrix
namespace UPEC

structure Tangent (k H : Type) [Field k] [Group H] where
  act {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H V) : Module.End k V
  nat {V W : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k H V) (σ : Representation k H W) (f : V →ₗ[k] W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) (v : V) : act σ (f v) = f (act ρ v)
  leib {V W Z : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (ρ : Representation k H V) (σ : Representation k H W) (π : Representation k H Z)
    (f : V →ₗ[k] W →ₗ[k] Z)
    (hf : ∀ g v w, f (ρ g v) (σ g w) = π g (f v w)) (v : V) (w : W) :
    act π (f v w) = f (act ρ v) w + f v (act σ w)

variable {k H V W : Type} [Field k] [Group H] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

def matRep {n : ℕ} (r : H →* Mat k n) : Representation k H (Vec k n) where
  toFun h := (r h).mulVecLin
  map_one' := by simp; rfl
  map_mul' g h := by simp [Matrix.mulVecLin_mul]; rfl

namespace Tangent

def zero : Tangent k H where
  act _ := 0
  nat := by intros; simp
  leib := by intros; simp

def add (X Y : Tangent k H) : Tangent k H where
  act ρ := X.act ρ + Y.act ρ
  nat ρ σ f hf v := by simp only [LinearMap.add_apply, X.nat ρ σ f hf, Y.nat ρ σ f hf, map_add]
  leib ρ σ π f hf v w := by
    simp only [LinearMap.add_apply, X.leib ρ σ π f hf, Y.leib ρ σ π f hf, map_add]
    abel

def smul (a : k) (X : Tangent k H) : Tangent k H where
  act ρ := a • X.act ρ
  nat ρ σ f hf v := by simp only [LinearMap.smul_apply, X.nat ρ σ f hf, map_smul]
  leib ρ σ π f hf v w := by
    simp only [LinearMap.smul_apply, X.leib ρ σ π f hf, map_smul, smul_add]

def conj (X : Tangent k H) (g : H) : Tangent k H where
  act ρ := ρ g * X.act ρ * ρ g⁻¹
  nat ρ σ f hf v := by simp only [mul_apply_eq_comp, ← hf, X.nat ρ σ f hf]
  leib ρ σ π f hf v w := by
    simp only [mul_apply_eq_comp, ← hf, X.leib ρ σ π f hf, map_add]
    have hv : ρ g (ρ g⁻¹ v) = v := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have hw : σ g (σ g⁻¹ w) = w := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hv, hw]

theorem stable (X : Tangent k H) (ρ : Representation k H V)
    (P : Submodule k V) (hp : ∀ g v, v ∈ P → ρ g v ∈ P) {v : V} (hv : v ∈ P) :
    X.act ρ v ∈ P := by
  have h := X.nat (ρ.subrepresentation P (fun g _ h => hp g _ h)) ρ P.subtype
    (fun _ _ => rfl) ⟨v, hv⟩
  exact h.symm ▸ (X.act (ρ.subrepresentation P (fun g _ h => hp g _ h)) ⟨v, hv⟩).property

end Tangent

def tangSpace (ρ : Representation k H V) : Submodule k (Module.End k V) := by
  refine closedSubspace k {A | ∃ X : Tangent k H, X.act ρ = A} ?_ ?_ ?_
  · exact ⟨Tangent.zero, rfl⟩
  · rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨Tangent.add X Y, rfl⟩
  · rintro a _ ⟨X, rfl⟩
    exact ⟨Tangent.smul a X, rfl⟩

theorem mem_tangSpace {ρ : Representation k H V} {A : Module.End k V} :
    A ∈ tangSpace ρ ↔ ∃ X : Tangent k H, X.act ρ = A := Iff.rfl

theorem tangSpace_conj (ρ : Representation k H V) (g : H) {A : Module.End k V}
    (h : A ∈ tangSpace ρ) : ρ g * A * ρ g⁻¹ ∈ tangSpace ρ := by
  obtain ⟨X, rfl⟩ := mem_tangSpace.mp h
  exact ⟨X.conj g, rfl⟩

end UPEC
