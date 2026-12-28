import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace TorExt

theorem perm : (∀ (F I:Type) [Field F] [Fintype I], Algebra.Smooth F (AddMonoidAlgebra F (I → ℤ))) →
    ∀ (Γ M:Type) [Group Γ] [Fintype Γ] [DecidableEq Γ]
 [AddCommGroup M] [Fintype M] [DecidableEq M] [DistribMulAction Γ M],
 ∃ φ:((Γ×M) → ℤ) →+ M,
 (∀ x,φ x=∑ γ:Γ,∑ m:M,x (γ,m) • (γ • m)) ∧ Function.Surjective φ ∧
 (∀ γ x,φ (fun gm => x (γ⁻¹*gm.1,gm.2))=γ • φ x) ∧
 ∀ (R:Type) [CommRing R],
 Function.Injective (fun f:M →+ Additive Rˣ => f.comp φ) ∧
 ∀ (F:Type) [Field F],
 ∃ ψ:AddMonoidAlgebra F ((Γ×M) → ℤ) →ₐ[F] AddMonoidAlgebra F M,
 (∀ x,ψ (AddMonoidAlgebra.single x (1:F))=AddMonoidAlgebra.single (φ x) (1:F)) ∧
 Function.Surjective ψ ∧ Algebra.Smooth F (AddMonoidAlgebra F ((Γ×M) → ℤ)) := by
  intro hs Γ M _ _ _ _ _ _ _
  let φ : ((Γ × M) → ℤ) →+ M :=
    { toFun := fun x => ∑ γ : Γ, ∑ m : M, x (γ,m) • (γ • m)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, sum_add_distrib] }
  have hφ : ∀ x, φ x = ∑ γ : Γ, ∑ m : M, x (γ,m) • (γ • m) := fun _ => rfl
  have hsur : Function.Surjective φ := by
    intro m
    refine ⟨fun gm => if gm.1 = 1 then if gm.2 = m then 1 else 0 else 0, ?_⟩
    rw [hφ, sum_eq_single (1 : Γ)]
    · simp
    · intro γ _ hγ
      simp [hγ]
    · simp
  refine ⟨φ, hφ, hsur, ?_, ?_⟩
  · intro γ x
    rw [hφ, hφ, ← Equiv.sum_comp (Equiv.mulLeft γ)
      (fun g : Γ => ∑ m : M, x (γ⁻¹ * g,m) • (g • m))]
    have he : ∀ g, Equiv.mulLeft γ g = γ * g := fun _ => rfl
    simp only [he, inv_mul_cancel_left, mul_smul, smul_sum]
    exact sum_congr rfl fun g _ => sum_congr rfl fun m _ => smul_comm (x (g,m)) γ (g • m)
  intro R _
  constructor
  · intro f g h
    apply AddMonoidHom.ext
    intro m
    obtain ⟨x, rfl⟩ := hsur m
    exact DFunLike.congr_fun h x
  intro F _
  let ψ := AddMonoidAlgebra.mapDomainAlgHom F F φ
  have hone : ∀ x, ψ (AddMonoidAlgebra.single x (1:F)) =
      AddMonoidAlgebra.single (φ x) (1:F) := fun x =>
    AddMonoidAlgebra.mapDomain_single (f := φ) (a := x) (r := (1:F))
  refine ⟨ψ, hone, ?_, hs F (Γ × M)⟩
  intro y
  induction y using AddMonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨x, rfl⟩ := hsur m
    exact ⟨_, hone x⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add ψ u v⟩
  | smul r a ha =>
    obtain ⟨u, rfl⟩ := ha
    exact ⟨r • u, map_smul ψ r u⟩

end TorExt
