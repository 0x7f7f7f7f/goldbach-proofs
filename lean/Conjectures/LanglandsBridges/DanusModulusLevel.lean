import Mathlib

theorem Conjectures.LanglandsBridges.DanusModulusLevel : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup V] [Module ℂ V] (P J : Subgroup G)
      (δ : ↥P →* ℝ) (τ : Representation ℂ (↥P) V) (v : V),
      IsClosed (P : Set G) → IsCompact (J : Set G) → Continuous δ →
      (∀ p, 0 < δ p) →
      (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      ∀ p : ↥P, p.val ∈ J → δ p = 1 ∧ (Real.sqrt (δ p) : ℂ) • τ p v = v) := by
  intro G V _ _ _ _ _ P J δ τ v hP hJ hδ hpos hτ p hp
  let C : Set ↥P := Subtype.val ⁻¹' (J : Set G)
  have hC : IsCompact C := hP.isClosedEmbedding_subtypeVal.isCompact_preimage hJ
  obtain ⟨M, hM⟩ := (hC.image hδ).bddAbove
  have hle : ∀ q : ↥P, q.val ∈ J → δ q ≤ 1 := by
    intro q hq
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    have : δ (q ^ n) ≤ M := hM ⟨q ^ n, by
      change (q ^ n).val ∈ J
      rw [Subgroup.coe_pow]; exact J.pow_mem hq n, rfl⟩
    rw [map_pow] at this
    linarith
  have h1 : δ p = 1 := by
    refine le_antisymm (hle p hp) ?_
    have h2 := hle p⁻¹ (J.inv_mem hp)
    have h3 : δ p * δ p⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    nlinarith [hpos p, hpos p⁻¹]
  exact ⟨h1, by rw [h1, hτ p hp]; simp⟩
