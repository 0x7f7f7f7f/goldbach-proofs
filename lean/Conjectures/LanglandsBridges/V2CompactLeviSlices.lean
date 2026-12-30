import Mathlib

theorem Conjectures.LanglandsBridges.V2CompactLeviSlices : (by
  classical
  exact
    ∀ (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
      (P N K : Subgroup G) (ι : M →* G) (C : Set G) (φ : G → ℂ),
      IsCompact C → IsOpen (K : Set G) →
      (∀ g, ∃ p ∈ P, ∃ c ∈ C, g = p*c) →
      (∀ p ∈ P, ∃ a ∈ N, ∃ m, p = a * ι m) →
      (∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N) →
      (∀ a ∈ N, ∀ g, φ (a*g) = φ g) → (∀ b ∈ K, ∀ g, φ (g*b) = φ g) →
      let cut := fun (f : G → ℂ) g m => f (ι m * g)
      let cyc := Submodule.span ℂ (Set.range (fun a : G => fun g => φ (g*a)))
      ∃ D : Finset G, (∀ c ∈ D, c ∈ C) ∧
        (∀ g, ∃ c ∈ D, ∃ b : M, ∀ m, cut φ g m = cut φ c (m*b)) ∧
        ∀ f ∈ cyc, ∀ g, cut f g ∈ Submodule.span ℂ
          {v : M → ℂ | ∃ c ∈ D, ∃ b : M, ∀ m, v m = cut φ c (m*b)}) := by
  classical
  intro G M _ _ _ _ P N K ι C φ hCc hKo hPC hPN hnorm hN hK cut cyc
  let U : G → Set G := fun c => (fun z => c⁻¹ * z) ⁻¹' (K : Set G)
  have hUo : ∀ c, IsOpen (U c) := fun c => hKo.preimage (continuous_const.mul continuous_id)
  have hCU : C ⊆ ⋃ c : C, U c.1 := by
    intro c hc
    refine Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ?_⟩
    show c⁻¹ * c ∈ (K : Set G)
    simp [K.one_mem]
  obtain ⟨t, ht⟩ := hCc.elim_finite_subcover (fun c : C => U c.1) (fun c => hUo c.1) hCU
  let D : Finset G := t.image Subtype.val
  have hDC : ∀ c ∈ D, c ∈ C := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    exact x.2
  have hcut : ∀ g : G, ∃ c ∈ D, ∃ b : M, ∀ m : M, cut φ g m = cut φ c (m * b) := by
    intro g
    rcases hPC g with ⟨p, hp, c₀, hc₀, rfl⟩
    rcases hPN p hp with ⟨a, ha, b, rfl⟩
    have hc₀U : c₀ ∈ ⋃ c ∈ t, U c.1 := ht hc₀
    rcases Set.mem_iUnion₂.mp hc₀U with ⟨⟨c, hcC⟩, hct, hmem⟩
    refine ⟨c, Finset.mem_image.mpr ⟨⟨c, hcC⟩, hct, rfl⟩, b, fun m => ?_⟩
    have hKmem : c⁻¹ * c₀ ∈ K := hmem
    have hNmem : ι m * a * (ι m)⁻¹ ∈ N := hnorm m a ha
    have heq : ι m * (a * ι b * c₀) = (ι m * a * (ι m)⁻¹) * (ι (m * b) * c) * (c⁻¹ * c₀) := by
      rw [map_mul]
      group
    change φ (ι m * (a * ι b * c₀)) = φ (ι (m * b) * c)
    rw [heq, hK (c⁻¹ * c₀) hKmem, hN (ι m * a * (ι m)⁻¹) hNmem]
  refine ⟨D, hDC, hcut, ?_⟩
  let S : Submodule ℂ (M → ℂ) :=
    Submodule.span ℂ {v : M → ℂ | ∃ c ∈ D, ∃ b : M, ∀ m, v m = cut φ c (m * b)}
  intro f hf g
  let L : (G → ℂ) →ₗ[ℂ] (M → ℂ) :=
    { toFun := fun h => cut h g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : cyc ≤ S.comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    show cut (fun x => φ (x * a)) g ∈ S
    have hrew : cut (fun x => φ (x * a)) g = cut φ (g * a) := by
      funext m
      change φ (ι m * g * a) = φ (ι m * (g * a))
      rw [mul_assoc]
    rw [hrew]
    exact Submodule.subset_span (hcut (g * a))
  exact hle hf
