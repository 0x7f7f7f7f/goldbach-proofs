import Mathlib

theorem Conjectures.LanglandsBridges.GeometricKernelInertiaConstants : (by
  classical
  exact
    ∀ (k F I : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
      (V : I → ValuationSubring (AlgebraicClosure F)),
      let G := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
      let S := {g : G | ∃ i, ∀ x ∈ V i, (V i).valuation (g x - x) < 1}
      let N := (Subgroup.normalClosure S).topologicalClosure
      ∀ x : AlgebraicClosure F, IsAlgebraic k x →
        (x ≠ 0 → ∀ i, (V i).valuation x = 1) ∧ ∀ g ∈ N, g x = x) := by
  classical
  intro k F I _ _ _ _ V G S N
  have val1 : ∀ x : AlgebraicClosure F, IsAlgebraic k x → x ≠ 0 → ∀ i, (V i).valuation x = 1 := by
    intro x hx hx0 i
    have hfd : FiniteDimensional k (IntermediateField.adjoin k {x}) := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    have hfin : Finite (IntermediateField.adjoin k {x}) := Module.finite_of_finite k
    let y : IntermediateField.adjoin k {x} := ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
    have hy : y ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    have h1 : (Units.mk0 y hy) ^ Nat.card (IntermediateField.adjoin k {x})ˣ = 1 := pow_card_eq_one'
    have h2 : x ^ Nat.card (IntermediateField.adjoin k {x})ˣ = 1 := by
      have h3 := congrArg ((algebraMap (IntermediateField.adjoin k {x}) (AlgebraicClosure F)).toMonoidHom.comp (Units.coeHom _)) h1
      rw [map_pow, map_one] at h3
      exact h3
    have h4 := congrArg (V i).valuation h2
    rw [map_pow, map_one] at h4
    exact (pow_eq_one_iff.mp h4).resolve_right (Nat.card_pos).ne'
  have galg : ∀ (g : G) (x : AlgebraicClosure F), IsAlgebraic k x → IsAlgebraic k (g x) := by
    intro g x hx
    exact (isAlgebraic_algHom_iff ((g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars k) g.injective).mpr hx
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {x | IsAlgebraic k x}
  have hE : ∀ g : G, g ∈ E.fixingSubgroup ↔ ∀ x, IsAlgebraic k x → g x = x := by
    intro g
    constructor
    · intro h x hx
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp h x (IntermediateField.subset_adjoin F _ hx)
    · intro h
      have h1 : E ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
        intro f hf
        have h2 : Subgroup.zpowers g ≤ MulAction.stabilizer G x := Subgroup.zpowers_le.mpr (h x hx)
        exact h2 hf
      exact (IntermediateField.le_iff_le _ _).mp h1 (Subgroup.mem_zpowers g)
  have hnorm : E.fixingSubgroup.Normal := ⟨by
    intro n hn g
    rw [hE] at hn ⊢
    intro x hx
    change g (n (g⁻¹ x)) = x
    rw [hn _ (galg _ _ hx)]
    exact g.apply_symm_apply x⟩
  have hSE : S ⊆ (E.fixingSubgroup : Set G) := by
    rintro g ⟨i, hg⟩
    rw [SetLike.mem_coe, hE]
    intro x hx
    by_contra hne
    have h0 : g x - x ≠ 0 := sub_ne_zero.mpr hne
    have hxV : x ∈ V i := by
      rw [← ValuationSubring.valuation_le_one_iff]
      by_cases hx0 : x = 0
      · rw [hx0, map_zero]; exact zero_le_one
      · rw [val1 x hx hx0 i]
    have h1 := hg x hxV
    rw [val1 _ ((galg g x hx).sub hx) h0 i] at h1
    exact lt_irrefl _ h1
  have hcl : IsClosed (E.fixingSubgroup : Set G) := by
    have e : (E.fixingSubgroup : Set G) = ⋂ x : {x : AlgebraicClosure F // IsAlgebraic k x},
        ((IntermediateField.adjoin F {x.val}).fixingSubgroup : Set G) := by
      ext g
      rw [SetLike.mem_coe, hE, Set.mem_iInter]
      constructor
      · intro h x
        have h1 : g ∈ E.fixingSubgroup := (hE g).mpr h
        refine IntermediateField.fixingSubgroup_antitone ?_ h1
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact IntermediateField.subset_adjoin F _ x.2
      · intro h x hx
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (h ⟨x, hx⟩) x (IntermediateField.mem_adjoin_simple_self F x)
    rw [e]
    refine isClosed_iInter fun x => ?_
    have : FiniteDimensional F (IntermediateField.adjoin F {x.val}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x.val).isIntegral
    exact IntermediateField.fixingSubgroup_isClosed _
  have hN : N ≤ E.fixingSubgroup :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal hSE) hcl
  exact fun x hx => ⟨fun h0 i => val1 x hx h0 i, fun g hg => (hE g).mp (hN hg) x hx⟩
