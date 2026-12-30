import Mathlib

theorem Conjectures.LanglandsBridges.V24Part5InertiaCocycleCorrection : (by
  classical
  exact
    ∀ (Γ D A H : Type) [Group Γ] [Group D] [CommGroup A] [Group H]
      [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace D]
      [TopologicalSpace A] [TopologicalSpace H] [IsTopologicalGroup H]
      (p : Γ →* D) (s : D →* Γ) (α : D →* MulAut A) (i : A →* H) (σ : Γ →* H),
      Continuous p → Continuous s → p.comp s = MonoidHom.id D →
      Topology.IsEmbedding i → Continuous σ →
      (∀ g a, σ g * i a * (σ g)⁻¹ = i (α (p g) a)) →
      (∀ g ∈ p.ker, σ g ∈ i.range) → (σ '' (p.ker : Set Γ)).Finite →
      ∃! z : Γ → A, Continuous z ∧ (Set.range z).Finite ∧
        (∀ g h, z (g*h) = z g * α (p g) (z h)) ∧
        (∀ d, z (s d) = 1) ∧ (∀ g ∈ p.ker, i (z g) * σ g = 1) ∧
        (∀ g, i (z g) * σ g = σ (s (p g))) ∧
        (α = 1 → ∀ g h, z (g*h) = z g * z h)) := by
  classical
  intro Γ D A H _ _ _ _ _ _ _ _ _ _ p s α i σ hp hs hps hi hσ hconj hker hfin
  have hps_apply : ∀ d, p (s d) = d := fun d => DFunLike.congr_fun hps d
  have hk_mem : ∀ g, s (p g) * g⁻¹ ∈ p.ker := by
    intro g
    rw [MonoidHom.mem_ker, map_mul, map_inv, hps_apply, mul_inv_cancel]
  let z : Γ → A := fun g => Classical.choose (hker (s (p g) * g⁻¹) (hk_mem g))
  have hz_spec : ∀ g, i (z g) = σ (s (p g) * g⁻¹) := fun g =>
    Classical.choose_spec (hker (s (p g) * g⁻¹) (hk_mem g))
  have hz_mul : ∀ g, i (z g) * σ g = σ (s (p g)) := by
    intro g
    rw [hz_spec, map_mul, map_inv, inv_mul_cancel_right]
  have hz_cont : Continuous z := by
    rw [hi.continuous_iff]
    have hcomp : i ∘ z = fun g => σ (s (p g)) * (σ g)⁻¹ := by
      funext g
      simp only [Function.comp_apply, hz_spec, map_mul, map_inv]
    rw [hcomp]
    exact (hσ.comp (hs.comp hp)).mul hσ.inv
  have hz_fin : (Set.range z).Finite := by
    have hsub : i '' Set.range z ⊆ σ '' (p.ker : Set Γ) := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨s (p g) * g⁻¹, hk_mem g, (hz_spec g).symm⟩
    exact (hfin.subset hsub).of_finite_image hi.injective.injOn
  have hz_cocycle : ∀ g h, z (g * h) = z g * α (p g) (z h) := by
    intro g h
    apply hi.injective
    have h1 : i (z g * α (p g) (z h)) = i (z g) * (σ g * i (z h) * (σ g)⁻¹) := by
      rw [map_mul, hconj]
    rw [h1, hz_spec, hz_spec, hz_spec]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
    simp only [inv_mul_cancel_left]
  have hz_norm : ∀ d, z (s d) = 1 := by
    intro d
    apply hi.injective
    rw [hz_spec, hps_apply, mul_inv_cancel, map_one, map_one]
  have hz_ker : ∀ g ∈ p.ker, i (z g) * σ g = 1 := by
    intro g hg
    rw [hz_mul, MonoidHom.mem_ker.mp hg, map_one, map_one]
  have hz_triv : α = 1 → ∀ g h, z (g * h) = z g * z h := by
    intro hα g h
    rw [hz_cocycle, hα]
    rfl
  refine ⟨z, ⟨hz_cont, hz_fin, hz_cocycle, hz_norm, hz_ker, hz_mul, hz_triv⟩, ?_⟩
  intro w hw
  funext g
  apply hi.injective
  have hwg : i (w g) * σ g = σ (s (p g)) := hw.2.2.2.2.2.1 g
  exact mul_right_cancel (hwg.trans (hz_mul g).symm)
