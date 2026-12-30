import Mathlib

theorem Conjectures.LanglandsBridges.V210Part14RegularCoefficientEvaluation : (by
  classical
  exact
    ∀ (k G V U : Type) [Field k] [Group G]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (ρ : Representation k G V) (σ : Representation k G U)
      (A : Subalgebra k (G → k)),
      (∀ v (l : V →ₗ[k] k), (fun g => l (ρ g⁻¹ v)) ∈ A) →
      (∀ u (l : U →ₗ[k] k), (fun g => l (σ g u)) ∈ A) →
      ∀ L : V →ₗ[k] U, ∃! T : V →ₗ[k] (G → U),
        (∀ g v x, T (ρ g v) x = σ g (T v (g⁻¹ * x))) ∧
        (∀ v (l : U →ₗ[k] k), (fun g => l (T v g)) ∈ A) ∧
        (∀ v, T v 1 = L v)) := by
  classical
  intro k G V U _ _ _ _ _ _ _ _ ρ σ A hρ hσ L
  let T := LinearMap.pi fun g => (σ g).comp (L.comp (ρ g⁻¹))
  have ht (v g) : T v g = σ g (L (ρ g⁻¹ v)) := rfl
  refine ⟨T,⟨?_,?_,fun v => by simp [ht]⟩,?_⟩
  · intro g v x
    rw [ht,ht,← mul_apply_eq_comp,← map_mul,mul_inv_rev,inv_inv,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]
  · intro v l
    let b := Module.finBasis k V
    have eq : (fun g => l (T v g)) =
        ∑ i, (fun g => b.coord i (ρ g⁻¹ v)) * (fun g => l (σ g (L (b i)))) := by
      ext g
      rw [ht]
      conv_lhs => rw [← b.sum_repr (ρ g⁻¹ v),map_sum,map_sum,map_sum]
      simp [map_sum,Finset.sum_apply,Module.Basis.coord_apply]
    rw [eq]
    exact A.sum_mem fun i _ => A.mul_mem (hρ _ _) (hσ _ _)
  · rintro F ⟨h,_,e⟩
    ext v g
    have hh := h g (ρ g⁻¹ v) g
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,inv_mul_cancel,e] at hh
    exact hh
