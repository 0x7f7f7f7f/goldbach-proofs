import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.AvgExact

/-! Linear extension from a subrepresentation, modulo the relations in a quotient. -/
noncomputable section

namespace TJ.Avg

variable {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]

variable {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem extension_mod (W : Submodule ℂ U) (F : U →ₗ[ℂ] Y)
    (p : U →ₗ[ℂ] V) (R₀ : Submodule ℂ V)
    (hk : ∀ v ∈ W, F v = 0 → p v ∈ R₀) :
    ∃ E : Y →ₗ[ℂ] V, ∀ v ∈ W, E (F v) - p v ∈ R₀ := by
  let f := F.domRestrict W
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  have he (x : W) : f (g (f x)) = f x := by
    have e : g (f x) = s (f.rangeRestrict x) :=
      LinearMap.ext_iff.mp hg (f.rangeRestrict x)
    rw [e]
    exact congrArg Subtype.val (LinearMap.ext_iff.mp hs (f.rangeRestrict x))
  refine ⟨p.comp (W.subtype.comp g), ?_⟩
  intro v hv
  change p (g (F v)).val - p v ∈ R₀
  rw [← map_sub]
  apply hk _ (W.sub_mem (g (F v)).property hv)
  rw [map_sub, sub_eq_zero]
  exact he ⟨v, hv⟩

variable {N : G → Prop} {ζ : G → ℂ} {S W : Submodule ℂ U}
    {σ : G →* Module.End ℂ U} {ρ : G →* Module.End ℂ V} {p : U →ₗ[ℂ] V}

theorem relation_le_comap (N : G → Prop) (ζ : G → ℂ)
    (hp : ∀ v ∈ W, ∀ a : G, p (σ a v) = ρ a (p v)) :
    R σ N ζ W ≤ (Rall ρ N ζ).comap p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, v, hv, rfl⟩
  change p (σ a v - ζ a • v) ∈ Rall ρ N ζ
  rw [map_sub, map_smul, hp v hv]
  exact Submodule.subset_span ⟨a, ha, p v, rfl⟩

theorem map_relations (N : G → Prop) (ζ : G → ℂ)
    (hp : ∀ v ∈ W, ∀ a : G, p (σ a v) = ρ a (p v))
    (hs : ∀ w : V, ∃ v ∈ W, p v = w) :
    (R σ N ζ W).map p = Rall ρ N ζ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (relation_le_comap N ζ hp)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, w, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hs w
  exact ⟨σ a v - ζ a • v, Submodule.subset_span ⟨a, ha, v, hv, rfl⟩,
    by rw [map_sub, map_smul, hp v hv]⟩

theorem lift_core (F : U →ₗ[ℂ] Y)
    (h1 : ζ 1 = 1) (hmul : ∀ a, N a → ∀ b, N b → ζ (a*b) = ζ a * ζ b)
    (hc : Cover σ N ζ S) (hker : ∀ v ∈ S, F v = 0 ↔ v ∈ R σ N ζ S)
    (hW : W ≤ S) (hp : ∀ v ∈ W, ∀ a : G, p (σ a v) = ρ a (p v))
    (hs : ∀ w : V, ∃ v ∈ W, p v = w) :
    ∃ E : Y →ₗ[ℂ] V, (∀ v ∈ W, E (F v) - p v ∈ Rall ρ N ζ) ∧
      ∀ v : V, ∃ x ∈ W.map F, v - E x ∈ Rall ρ N ζ := by
  have hk (v : U) (hv : v ∈ W) (hz : F v = 0) : p v ∈ Rall ρ N ζ := by
    have hm : v ∈ W ⊓ R σ N ζ S := ⟨hv, (hker v (hW hv)).mp hz⟩
    exact relation_le_comap N ζ hp (exact_le h1 hmul hc W hm)
  obtain ⟨E, he⟩ := extension_mod W F p (Rall ρ N ζ) hk
  refine ⟨E, he, ?_⟩
  intro w
  obtain ⟨v, hv, rfl⟩ := hs w
  refine ⟨F v, ⟨v, hv, rfl⟩, ?_⟩
  simpa only [neg_sub] using (Rall ρ N ζ).neg_mem (he v hv)

end TJ.Avg
