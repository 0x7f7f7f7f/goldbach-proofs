import Mathlib

theorem Conjectures.LanglandsBridges.DanusLocalFixedBound : (by
  classical
  exact
    ∀ (A B V : Type) [Group A] [Group B] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (A × B) V) (v : V) (K : Subgroup A) (J : Subgroup B),
      let L := Submodule.span ℂ (Set.range (fun a : A => ρ (a,1) v))
      ∀ (U : Submodule ℂ (↥L)) (D : Submodule ℂ V) [FiniteDimensional ℂ D],
      (∀ b ∈ J, ρ (1,b) v = v) →
      (∀ x : ↥L, x ∈ U ↔ ∀ a ∈ K, ρ (a,1) x.val = x.val) →
      (∀ x, x ∈ D ↔ ∀ a ∈ K, ∀ b ∈ J, ρ (a,b) x = x) →
      (∀ x : ↥L, x ∈ U ↔ x.val ∈ D) ∧
      FiniteDimensional ℂ U ∧ Module.finrank ℂ U ≤ Module.finrank ℂ D) := by
  intro A B V _ _ _ _ ρ v K J L U D _ hJ hU hD
  have hm : ∀ (g h : A × B) (x : V), ρ g (ρ h x) = ρ (g * h) x := by
    intro g h x; rw [map_mul]; rfl
  have hLJ : ∀ x ∈ L, ∀ b ∈ J, ρ (1, b) x = x := by
    intro x hx b hb
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      simp only
      rw [hm, show ((1 : A), b) * (a, 1) = (a, 1) * (1, b) by simp, ← hm, hJ b hb]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul t x _ hx => rw [map_smul, hx]
  have hiff : ∀ x : ↥L, x ∈ U ↔ x.val ∈ D := by
    intro x
    rw [hU, hD]
    constructor
    · intro h a ha b hb
      rw [show (a, b) = (a, (1 : B)) * (1, b) by simp, ← hm, hLJ x.val x.2 b hb, h a ha]
    · intro h a ha; exact h a ha 1 J.one_mem
  let f : U →ₗ[ℂ] D := (L.subtype.comp U.subtype).codRestrict D fun x => (hiff x.val).1 x.2
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : D => z.val) h))
  exact ⟨hiff, Module.Finite.of_injective f hf, LinearMap.finrank_le_finrank_of_injective hf⟩
