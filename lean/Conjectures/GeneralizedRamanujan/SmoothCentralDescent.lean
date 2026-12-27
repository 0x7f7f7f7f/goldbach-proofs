import Mathlib

theorem Conjectures.GeneralizedRamanujan.SmoothCentralDescent : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* Module.End ℂ V) (χ : Subgroup.center G →* ℂˣ) (x y : V), IsOpen {g : G | π g x = x} → (∀ z, ‖(χ z : ℂ)‖ = 1) → (∀ z t, π z.val t = (χ z : ℂ) • t) → ∃! (c : G ⧸ Subgroup.center G → ℝ), IsLocallyConstant c ∧ ∀ g : G, c (QuotientGroup.mk g) = ‖inner ℂ (π g x) y‖) := by
  classical
  intro G _ _ _ V _ _ π χ x y hopen hunit hcent
  let f : G → ℝ := fun g => ‖inner ℂ (π g x) y‖
  have hfz : ∀ (g : G) (z : Subgroup.center G), f (g * z.val) = f g := by
    intro g z
    dsimp [f]
    rw [map_mul, mul_apply_eq_comp, hcent z x, map_smul, inner_smul_left, norm_mul]
    simp [hunit z]
  let c : G ⧸ Subgroup.center G → ℝ := Quotient.lift f (by
    intro a b hab
    have hz : a⁻¹ * b ∈ Subgroup.center G := QuotientGroup.leftRel_apply.mp hab
    have hmul : b = a * (⟨a⁻¹ * b, hz⟩ : Subgroup.center G).val := by simp
    rw [hmul, hfz])
  have hc_mk : ∀ g : G, c (QuotientGroup.mk g) = f g := fun _ => rfl
  have hc_lc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro r
    have hpre : (QuotientGroup.mk : G → G ⧸ Subgroup.center G) ⁻¹' (c ⁻¹' {r}) = f ⁻¹' {r} := by
      ext g; simp [hc_mk]
    have hopen_f : IsOpen (f ⁻¹' {r}) := by
      rw [isOpen_iff_mem_nhds]
      intro g₀ hg₀
      let S : Set G := {s : G | π s x = x}
      have hU : IsOpen ((g₀ * ·) '' S) := (isOpenMap_mul_left g₀) S hopen
      have hg0U : g₀ ∈ (g₀ * ·) '' S := ⟨1, by change π 1 x = x; simp, by simp⟩
      have hsub : (g₀ * ·) '' S ⊆ f ⁻¹' {r} := by
        rintro _ ⟨s, hs, rfl⟩
        change f (g₀ * s) = r
        have hsx : π s x = x := hs
        have hfeq : f (g₀ * s) = f g₀ := by
          dsimp [f]
          rw [map_mul, mul_apply_eq_comp, hsx]
        rw [hfeq]
        exact hg₀
      exact Filter.mem_of_superset (hU.mem_nhds hg0U) hsub
    exact isOpen_coinduced.mpr (hpre.symm ▸ hopen_f)
  refine ⟨c, ⟨hc_lc, hc_mk⟩, ?_⟩
  rintro c' ⟨_, hc'⟩
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [hc' g, hc_mk g]
