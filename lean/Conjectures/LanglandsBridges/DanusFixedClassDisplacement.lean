import Mathlib

theorem Conjectures.LanglandsBridges.DanusFixedClassDisplacement : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [Fintype I] [AddCommGroup V] [Module k V]
      (A : (I → k) →ₗ[k] V) (b : I → k),
      ((∃ l : V →ₗ[k] k, ∀ i, l (A (Pi.single i 1)) = b i) ∧
        (∀ x, A x = 0 → ∑ i, b i*x i = 0)) ∨
      (∃ x, A x = 0 ∧ ∑ i, b i*x i = 1)) := by
  classical
  intro k I V _ _ _ _ A b
  let L : (I → k) →ₗ[k] k :=
    { toFun := fun x => ∑ i, b i * x i
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  by_cases h : LinearMap.ker A ≤ LinearMap.ker L
  · left
    refine ⟨?_, fun x hx => h (show x ∈ LinearMap.ker A from hx)⟩
    have hs : Function.Surjective A.rangeRestrict := by
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
    have hk : LinearMap.ker A.rangeRestrict ≤ LinearMap.ker L := by
      rw [LinearMap.ker_rangeRestrict]
      exact h
    let f : LinearMap.range A →ₗ[k] k := LinearMap.liftOfSurjective hs ⟨L, hk⟩
    obtain ⟨l,hl⟩ := f.exists_extend
    refine ⟨l, fun i => ?_⟩
    change (l.comp (LinearMap.range A).subtype) (A.rangeRestrict (Pi.single i 1)) = _
    have he (x) : f (A.rangeRestrict x) = L x := LinearMap.equivOfSurjective_apply hs hk
    rw [hl, he]
    simp [L, Pi.single_apply]
  · right
    obtain ⟨x,hx,hne⟩ := Set.not_subset.mp h
    change L x ≠ 0 at hne
    refine ⟨(L x)⁻¹ • x, ?_, ?_⟩
    · rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero]
    · change L ((L x)⁻¹ • x) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
