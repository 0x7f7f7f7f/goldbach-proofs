import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators

theorem Conjectures.Liuxiv.FiniteOrbitFixedLift : (∀ (K G B C : Type) [Field K] [CharZero K] [Group G]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  (ρ : Representation K G B) (σ : Representation K G C) (p : B →ₗ[K] C),
  Function.Surjective p →
  (∀ g b, p (ρ g b) = σ g (p b)) →
  (∀ b, (Set.range fun g => ρ g b).Finite) →
  ∀ c : C, (∀ g, σ g c = c) → ∃ b : B, p b = c ∧ ∀ g, ρ g b = b) := by
  classical
  intro K G B C _ _ _ _ _ _ _ ρ σ p hsur hi hf c hc
  obtain ⟨x,hx⟩ := hsur c
  let S := (hf x).toFinset
  have mem (v) : v ∈ S ↔ ∃ g : G, ρ g x = v := (hf x).mem_toFinset
  have hn : S.Nonempty := ⟨ρ 1 x,(mem _).mpr ⟨1,rfl⟩⟩
  have hn' : (S.card:K) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hn
  refine ⟨(S.card:K)⁻¹ • ∑ y ∈ S, y,?_,?_⟩
  · have hs (v) (hv : v ∈ S) : p v = c := by
      obtain ⟨g,rfl⟩ := (mem _).mp hv
      rw [hi,hx,hc]
    rw [map_smul,map_sum,Finset.sum_congr rfl hs,Finset.sum_const,← Nat.cast_smul_eq_nsmul K,
      inv_smul_smul₀ hn']
  · intro g
    rw [map_smul,map_sum]
    congr 1
    refine Finset.sum_bij (fun y _ => ρ g y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      obtain ⟨u,rfl⟩ := (mem _).mp hy
      exact (mem _).mpr ⟨g*u,by rw [map_mul];rfl⟩
    · intro y _ z _ he
      simpa only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
        using congrArg (ρ g⁻¹) he
    · intro y hy
      obtain ⟨u,rfl⟩ := (mem _).mp hy
      exact ⟨_,(mem _).mpr ⟨g⁻¹*u,rfl⟩,by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]⟩
