import Mathlib

theorem Conjectures.GeneralizedRamanujan.WeightSpanCutoff : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : Module.End ℂ V), let D := fun m : ℕ => Submodule.span ℂ {x : V | ∃ k : ℕ, m ≤ k ∧ H x = (k : ℂ) • x}; ∀ [FiniteDimensional ℂ V], ∃ b : ℕ, ∀ m ≥ b, D m = ⊥) := by
  classical
  intro V _ _ H D _
  have inj : Function.Injective (fun n : ℕ => (n:ℂ)) := Nat.cast_injective
  obtain ⟨b,hb⟩ := (H.finite_hasEigenvalue.preimage inj.injOn).bddAbove
  refine ⟨b+1, ?_⟩
  intro m hm
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro x ⟨k,hk,h⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  by_contra hne
  have hx : H.HasEigenvalue (k : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h,hne⟩
  have le : k ≤ b := hb (show k ∈ (fun n : ℕ => (n : ℂ)) ⁻¹' {a | H.HasEigenvalue a} from hx)
  omega
