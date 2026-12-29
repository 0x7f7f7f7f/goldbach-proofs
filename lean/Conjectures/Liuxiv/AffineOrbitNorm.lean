import Mathlib

namespace AffineOrbitAux

theorem exists_dual_avoid {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (s : Finset V) (hs : ∀ v ∈ s, v ≠ 0) :
    ∃ ℓ : V →ₗ[K] K, ∀ v ∈ s, ℓ v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v s hvs ih =>
    obtain ⟨ℓ0, h0⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
    have hv : v ≠ 0 := hs v (Finset.mem_insert_self v s)
    obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[K] K, φ v ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff K v).mp hcon)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert v s).image fun u => -ℓ0 u / φ u)
    refine ⟨ℓ0 + t • φ, ?_⟩
    intro w hw
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    intro hzero
    by_cases hφw : φ w = 0
    · rw [hφw, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact hφ hφw
      · exact h0 w hws hzero
    · have htw : t = -ℓ0 w / φ w := by
        rw [eq_div_iff hφw]
        linear_combination hzero
      exact ht (Finset.mem_image.mpr ⟨w, hw, htw.symm⟩)

end AffineOrbitAux

theorem Conjectures.Liuxiv.AffineOrbitNorm : (∀ (K W V : Type) [Field K] [Infinite K] [Group W] [Fintype W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ρ : Representation K W V) (x y : V),
  (∃ g : W, ρ g x = y) ↔
    ∀ (ℓ : V →ₗ[K] K) (b : K),
      (∏ g : W, (ℓ (ρ g x) - b)) = ∏ g : W, (ℓ (ρ g y) - b)) := by
  intro K W V _ _ _ _ _ _ _ ρ x y
  classical
  constructor
  · rintro ⟨g0, rfl⟩ ℓ b
    symm
    have hmul : ∀ g, ρ g (ρ g0 x) = ρ (g * g0) x := fun g => by
      rw [map_mul]
      rfl
    simp_rw [hmul]
    exact Fintype.prod_equiv (Equiv.mulRight g0) _ _ (fun g => rfl)
  · intro h
    by_contra hne
    push_neg at hne
    obtain ⟨ℓ, hℓ⟩ := AffineOrbitAux.exists_dual_avoid (K := K)
      (Finset.univ.image fun g => ρ g x - y) (by
        intro v hv
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hv
        exact sub_ne_zero.mpr (hne g))
    have h1 := h ℓ (ℓ y)
    have hR : ∏ g : W, (ℓ (ρ g y) - ℓ y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
    rw [hR] at h1
    obtain ⟨g, _, hg⟩ := Finset.prod_eq_zero_iff.mp h1
    apply hℓ (ρ g x - y) (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩)
    rw [map_sub]
    exact hg
