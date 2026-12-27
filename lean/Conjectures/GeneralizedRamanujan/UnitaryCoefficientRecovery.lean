import Mathlib

theorem Conjectures.GeneralizedRamanujan.UnitaryCoefficientRecovery : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* Module.End ℂ V) (τ : G →* Module.End ℂ V) (χ : G →* ℂˣ) [MeasurableSpace (G ⧸ Subgroup.center G)] (μ : MeasureTheory.Measure (G ⧸ Subgroup.center G)), IsOpen (χ.ker : Set G) → (∀ g, ‖(χ g : ℂ)‖ = 1) → (∀ g x, τ g x = (χ g : ℂ) • π g x) → (∀ x : V, IsOpen {g : G | π g x = x} ↔ IsOpen {g : G | τ g x = x}) ∧ ((∀ x y : V, IsOpen {g : G | π g x = x} → IsOpen {g : G | π g y = y} → ∃ c : G ⧸ Subgroup.center G → ℝ, (∀ g : G, c (QuotientGroup.mk g) = ‖inner ℂ (π g x) y‖) ∧ ∀ ε : ℝ, 0 < ε → MeasureTheory.MemLp c (ENNReal.ofReal (2 + ε)) μ) ↔ (∀ x y : V, IsOpen {g : G | τ g x = x} → IsOpen {g : G | τ g y = y} → ∃ c : G ⧸ Subgroup.center G → ℝ, (∀ g : G, c (QuotientGroup.mk g) = ‖inner ℂ (τ g x) y‖) ∧ ∀ ε : ℝ, 0 < ε → MeasureTheory.MemLp c (ENNReal.ofReal (2 + ε)) μ))) := by
  classical
  intro G _ _ _ V _ _ π τ χ _ μ hker hunit htw
  have hstab_sub : ∀ (ρ : G →* Module.End ℂ V) (x : V),
      ∃ H : Subgroup G, (H : Set G) = {g : G | ρ g x = x} := by
    intro ρ x
    refine ⟨{
      carrier := {g : G | ρ g x = x}
      one_mem' := by simp
      mul_mem' := fun ha hb => by
        change ρ (_ * _) x = x
        rw [map_mul, mul_apply_eq_comp, hb, ha]
      inv_mem' := fun {a} ha => by
        change ρ a⁻¹ x = x
        have h := congrArg (ρ a⁻¹) ha
        have h1 : ρ a⁻¹ (ρ a x) = x := by
          have := congrArg (fun f : Module.End ℂ V => f x) (by rw [← map_mul, inv_mul_cancel, map_one] : ρ a⁻¹ * ρ a = 1)
          simpa [mul_apply_eq_comp] using this
        rw [h1] at h
        exact h.symm
    }, rfl⟩
  have hstab_iff : ∀ x : V, IsOpen {g : G | π g x = x} ↔ IsOpen {g : G | τ g x = x} := by
    intro x
    obtain ⟨Hπ, hHπ⟩ := hstab_sub π x
    obtain ⟨Hτ, hHτ⟩ := hstab_sub τ x
    constructor
    · intro hopen
      rw [← hHτ]
      have hU : IsOpen ({g : G | π g x = x} ∩ (χ.ker : Set G)) := hopen.inter hker
      have h1U : (1 : G) ∈ ({g : G | π g x = x} ∩ (χ.ker : Set G)) := ⟨by simp, χ.ker.one_mem⟩
      have hsub : {g : G | π g x = x} ∩ (χ.ker : Set G) ⊆ (Hτ : Set G) := by
        rintro g ⟨hg1, hg2⟩
        rw [hHτ]
        change τ g x = x
        have hχ1 : χ g = 1 := hg2
        rw [htw g x, hχ1, Units.val_one, one_smul, hg1]
      exact Subgroup.isOpen_of_mem_nhds Hτ (Filter.mem_of_superset (hU.mem_nhds h1U) hsub)
    · intro hopen
      rw [← hHπ]
      have hU : IsOpen ({g : G | τ g x = x} ∩ (χ.ker : Set G)) := hopen.inter hker
      have h1U : (1 : G) ∈ ({g : G | τ g x = x} ∩ (χ.ker : Set G)) := ⟨by simp, χ.ker.one_mem⟩
      have hsub : {g : G | τ g x = x} ∩ (χ.ker : Set G) ⊆ (Hπ : Set G) := by
        rintro g ⟨hg1, hg2⟩
        rw [hHπ]
        change π g x = x
        have hχ1 : χ g = 1 := hg2
        have htg : τ g x = x := hg1
        rw [htw g x, hχ1, Units.val_one, one_smul] at htg
        exact htg
      exact Subgroup.isOpen_of_mem_nhds Hπ (Filter.mem_of_superset (hU.mem_nhds h1U) hsub)
  have hnorm_eq : ∀ (g : G) (x y : V), ‖inner ℂ (τ g x) y‖ = ‖inner ℂ (π g x) y‖ := by
    intro g x y
    rw [htw g x, inner_smul_left, norm_mul]
    simp [hunit g]
  refine ⟨hstab_iff, ?_⟩
  constructor
  · intro h x y hx hy
    obtain ⟨c, hc, hlp⟩ := h x y ((hstab_iff x).mpr hx) ((hstab_iff y).mpr hy)
    exact ⟨c, fun g => (hc g).trans (hnorm_eq g x y).symm, hlp⟩
  · intro h x y hx hy
    obtain ⟨c, hc, hlp⟩ := h x y ((hstab_iff x).mp hx) ((hstab_iff y).mp hy)
    exact ⟨c, fun g => (hc g).trans (hnorm_eq g x y), hlp⟩
