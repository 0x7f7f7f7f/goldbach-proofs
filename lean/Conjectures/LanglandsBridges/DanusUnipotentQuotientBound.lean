import Mathlib

theorem Conjectures.LanglandsBridges.DanusUnipotentQuotientBound : (by
  classical
  exact
    ∀ (Q D : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Group D] [Fintype D] (q : Q →* D) (N : Subgroup Q) (s u : Q) (h : ℕ),
      IsClosed (N : Set Q) → IsClosed (q.ker : Set Q) →
      Commute s u → s ^ h = 1 → s*u ∈ N →
      let m := h * Fintype.card D
      Subgroup.topologicalClosure (Subgroup.zpowers (u ^ m)) ≤ N ⊓ q.ker ∧
      ∀ x ∈ Subgroup.topologicalClosure (Subgroup.zpowers u),
        x ^ m ∈ N ⊓ q.ker) := by
  intro Q D _ _ _ _ _ q N s u h hN hk hc hs hu m
  have he : u ^ m ∈ N ⊓ q.ker := by
    constructor
    · have h1 := N.pow_mem hu h
      rw [hc.mul_pow,hs,one_mul] at h1
      rw [show m = h * Fintype.card D from rfl,pow_mul]
      exact N.pow_mem h1 _
    · change q (u ^ m) = 1
      rw [map_pow,show m = h * Fintype.card D from rfl,pow_mul]
      exact pow_card_eq_one
  have hclosed : IsClosed ((N ⊓ q.ker : Subgroup Q) : Set Q) := hN.inter hk
  have hsub := Subgroup.zpowers_le.mpr he
  refine ⟨closure_minimal hsub hclosed,?_⟩
  intro x hx
  apply closure_minimal (t := {y : Q | y ^ m ∈ N ⊓ q.ker}) _ (hclosed.preimage (continuous_id.pow m)) hx
  rintro _ ⟨z,rfl⟩
  change (u ^ z)^m ∈ N ⊓ q.ker
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  exact (N ⊓ q.ker : Subgroup Q).zpow_mem he _
