import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.AvgBasic

/-! Simultaneous twisted averaging over a subgroup with finite orbits. -/
noncomputable section

namespace TJ.Avg

variable {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]

variable (ρ : G →* Module.End ℂ U) (ζ : G → ℂ) (K : Subgroup G)

private def twisted (h1 : ζ 1 = 1)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, ζ (a*b) = ζ a * ζ b) :
    K →* Module.End ℂ U where
  toFun a := (ζ a)⁻¹ • ρ a
  map_one' := by
    change (ζ 1)⁻¹ • ρ 1 = 1
    rw [h1, inv_one, map_one, one_smul]
  map_mul' a b := by
    ext v
    change (ζ (a.val * b.val))⁻¹ • ρ (a.val * b.val) v =
      (ζ a)⁻¹ • ρ a ((ζ b)⁻¹ • ρ b v)
    rw [hmul a a.property b b.property, mul_inv, map_mul, mul_apply_eq_comp,
      map_smul, smul_smul]

/-- On the specified vectors the sum intertwines right translation with
the character, and the resulting vectors themselves transform by the character. -/
theorem finite_twisted (t : Finset U) (h1 : ζ 1 = 1)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, ζ (a*b) = ζ a * ζ b)
    (hζ : (ζ '' (K : Set G)).Finite)
    (ho : ∀ v ∈ t, ((fun a : G => ρ a v) '' (K : Set G)).Finite) :
    ∃ s : Finset G, s.Nonempty ∧ (∀ c ∈ s, c ∈ K ∧ ζ c ≠ 0) ∧
      ∀ v ∈ t, ∀ a ∈ K, sumMap ρ ζ s (ρ a v) = ζ a • sumMap ρ ζ s v ∧
        ρ a (sumMap ρ ζ s v) = ζ a • sumMap ρ ζ s v := by
  classical
  let π := twisted ρ ζ K h1 hmul
  have hne (a : G) (ha : a ∈ K) : ζ a ≠ 0 := by
    have h := hmul a ha a⁻¹ (K.inv_mem ha)
    rw [mul_inv_cancel, h1] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)
  have hπ (v : U) (hv : v ∈ t) : (Set.range fun a : K => π a v).Finite := by
    refine ((hζ.prod (ho v hv)).image (fun p : ℂ × U => p.1⁻¹ • p.2)).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨(ζ a, ρ a v), ⟨⟨a, a.property, rfl⟩, ⟨a, a.property, rfl⟩⟩, rfl⟩
  obtain ⟨r, hr, hav⟩ := finite_reps π t hπ
  let s := r.image (fun a : K => a.val)
  have hs (u : U) : sumMap ρ ζ s u = ∑ a ∈ r, π a u := by
    rw [sumMap_apply]
    unfold s
    rw [Finset.sum_image Subtype.val_injective.injOn]
    rfl
  refine ⟨s, hr.image _, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨b.property, hne _ b.property⟩
  · intro v hv a ha
    let b : K := ⟨a, ha⟩
    constructor
    · apply (inv_smul_eq_iff₀ (hne a ha)).mp
      rw [← map_smul]
      change sumMap ρ ζ s (π b v) = _
      rw [hs, hs]
      simpa only [one_mul, map_mul, mul_apply_eq_comp] using hav v hv 1 b
    · apply (inv_smul_eq_iff₀ (hne a ha)).mp
      change π b (sumMap ρ ζ s v) = _
      rw [hs, map_sum]
      simpa only [mul_one, map_mul, mul_apply_eq_comp] using hav v hv b 1

end TJ.Avg
