import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyIntrinsicInertia :
  (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
      (ι : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) (U : Set (ValuationSubring F)),
      let S := {g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F |
        ∃ R ∈ U, ∃ V : ValuationSubring (AlgebraicClosure F),
        (∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ V ↔ x ∈ R) ∧
        ∀ x ∈ V, V.valuation (g x - x) < 1}
      let N := (Subgroup.normalClosure S).topologicalClosure
      letI : N.Normal := Subgroup.is_normal_topologicalClosure _
      let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))⁻¹
      (∀ x : F, IsAlgebraic k x → ∃ c : k, algebraMap k F c = x) →
      ∃! r : ((AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ N) →*
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k),
        Continuous r ∧ Function.Surjective r ∧
        (∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) x, ι (r (QuotientGroup.mk g) x) = g (ι x)) ∧
        Dense {g | ∃ n : ℤ, r g = φ ^ n}) := by
  classical
  intro k F _ _ _ _ ι U S N φ full
  let : N.Normal := Subgroup.is_normal_topologicalClosure _
  let _ := ι.toAlgebra
  let r₀ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →ₜ*
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) := Field.absoluteGaloisGroup.mapOfAlgebra k F
  have hcompact : CompactSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) := by
    let E := AlgebraicClosure F
    let P := perfectClosure F E
    have : IsGalois P E := by
      rw [isGalois_iff]
      constructor <;> infer_instance
    let f : (E ≃ₐ[P] E) →* (E ≃ₐ[F] E) := AlgEquiv.restrictScalarsHom F
    have hf : Function.Surjective f := by
      intro σ
      have hfix (x : P) : σ x.val = x.val := by
        obtain ⟨n,y,hy⟩ := mem_perfectClosure_iff.mp x.property
        have := expChar_of_injective_algebraMap (algebraMap F E).injective (ringExpChar F)
        apply iterateFrobenius_inj E (ringExpChar F) n
        simp only [iterateFrobenius_def, ← map_pow, ← hy, σ.commutes]
      exact ⟨{ σ.toRingEquiv with commutes' := hfix },rfl⟩
    have hc : Continuous f := by
      apply continuous_of_continuousAt_one f
      rw [ContinuousAt, map_one]
      refine ((galGroupBasis P E).nhds_one_hasBasis.tendsto_iff
        (galGroupBasis F E).nhds_one_hasBasis).mpr ?_
      rintro _ ⟨_, ⟨K, hK : FiniteDimensional F K, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨IntermediateField.adjoin P (K : Set E), ?_, rfl⟩, rfl⟩, fun σ hσ x => ?_⟩
      · have : Algebra.EssFiniteType P (IntermediateField.adjoin P (K : Set E)) := by
          have : Algebra.EssFiniteType F K := inferInstance
          rw [IntermediateField.essFiniteType_iff] at this ⊢
          obtain ⟨s,rfl⟩ := this
          rw [IntermediateField.adjoin_adjoin_right]
          exact ⟨s,rfl⟩
        exact Algebra.finite_of_essFiniteType_of_isAlgebraic
      · exact hσ ⟨x,IntermediateField.subset_adjoin _ _ x.property⟩
    exact hf.compactSpace hc
  have hsur : Function.Surjective r₀ := by
    let E := AlgebraicClosure F
    let K := AlgebraicClosure k
    let P := perfectClosure F E
    have : IsGalois P E := by rw [isGalois_iff]; constructor <;> infer_instance
    have : IsGalois k K := by rw [isGalois_iff]; constructor <;> infer_instance
    have : CompactSpace ((AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := hcompact
    let R : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (K ≃ₐ[k] K) := r₀.toMonoidHom
    have hc : Continuous R := r₀.continuous
    let H : ClosedSubgroup (K ≃ₐ[k] K) := ⟨R.range,(isCompact_range hc).isClosed⟩
    have hf : IntermediateField.fixedField H.toSubgroup = ⊥ := by
      apply bot_unique
      intro x hx
      have hfix (σ : E ≃ₐ[F] E) : σ (ι x) = ι x := by
        have h := (IntermediateField.mem_fixedField_iff H.toSubgroup x).mp hx (R σ) ⟨σ,rfl⟩
      
        exact ((σ.restrictScalars k).restrictNormal_commutes K x).symm.trans (congrArg (ι) h)
      have hp : ι x ∈ P := by
        obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥P)
          (K := E) (ι x)).mpr fun σ => hfix (σ.restrictScalars F)
        exact (show (u : E) = ι x from hu) ▸ u.property
      obtain ⟨n,y,hy⟩ := mem_perfectClosure_iff.mp hp
      have halg : IsAlgebraic k y := by
        let j := IsScalarTower.toAlgHom k F E
        apply (isAlgebraic_algHom_iff j j.injective).mp
        change IsAlgebraic k (algebraMap F E y)
        rw [hy, ← map_pow]
        exact (isAlgebraic_algHom_iff (ι) (ι).injective).mpr
          (Algebra.IsAlgebraic.isAlgebraic _)
      obtain ⟨a,rfl⟩ := full y halg
      have he : algebraMap k K a = x ^ (ringExpChar F)^n := by
        apply (ι).injective
        rw [map_pow]
        exact ((ι).commutes a).trans ((IsScalarTower.algebraMap_apply k F E a).trans hy)
      have := expChar_of_injective_algebraMap (algebraMap k F).injective (ringExpChar k)
      have eq := ringExpChar.eq F (ringExpChar k)
      rw [eq] at he
      obtain ⟨b,hb⟩ := (Finite.surjective_of_injective (iterateFrobenius_inj k (ringExpChar k) n)) a
      apply IntermediateField.mem_bot.mpr
      refine ⟨b,?_⟩
      have := expChar_of_injective_algebraMap (algebraMap k K).injective (ringExpChar k)
      apply iterateFrobenius_inj K (ringExpChar k) n
      rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← he]
      exact congrArg (algebraMap k K) hb
    have hh := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hf,IntermediateField.fixingSubgroup_bot] at hh
    exact MonoidHom.range_eq_top.mp (show R.range = ⊤ from hh.symm)
  have hdense : Dense (Subgroup.zpowers φ : Set (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) := by
    let K := AlgebraicClosure k
    have : IsGalois k K := by rw [isGalois_iff];constructor <;> infer_instance
    let H : ClosedSubgroup (K ≃ₐ[k] K) :=
      ⟨(Subgroup.zpowers (φ)).topologicalClosure,isClosed_closure⟩
    have hf : IntermediateField.fixedField H.toSubgroup = ⊥ := by
      apply bot_unique
      intro x hx
      have hmem : (φ)⁻¹ ∈ H.toSubgroup :=
        H.toSubgroup.inv_mem (subset_closure (Subgroup.mem_zpowers (φ)))
      have h := (IntermediateField.mem_fixedField_iff H.toSubgroup x).mp hx _ hmem
      have hpow : x ^ Fintype.card k = x := h
      have hs : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial k).Splits := by
        rw [Polynomial.splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
        simp
      apply IntermediateField.mem_bot.mpr
      apply hs.mem_range_of_isRoot (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) (i := algebraMap k K)
      simp [Polynomial.IsRoot,hpow]
    have hh := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hf,IntermediateField.fixingSubgroup_bot] at hh
    intro x
    exact (show x ∈ H.toSubgroup from (show H.toSubgroup = ⊤ from hh.symm) ▸ Subgroup.mem_top x)
  have restricts (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure k) :
      ι (r₀ σ x) = σ (ι x) :=
    (σ.restrictScalars k).restrictNormal_commutes (AlgebraicClosure k) x
  have hn : N ≤ r₀.toMonoidHom.ker := by
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      rintro g ⟨_,_,V,_,hg⟩
      have hu (x : AlgebraicClosure k) (hx : x ≠ 0) : V.valuation (ι x) = 1 := by
        let K := IntermediateField.adjoin k ({x} : Set (AlgebraicClosure k))
        have : FiniteDimensional k K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
        let : Finite K := Module.finite_of_finite k
        let : Fintype K := Fintype.ofFinite K
        let y : K := ⟨x,IntermediateField.mem_adjoin_simple_self k x⟩
        have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
        have h := congrArg K.val (FiniteField.pow_card_sub_one_eq_one y hy)
        rw [map_pow,map_one] at h
        have e : x ^ (Fintype.card K - 1) = 1 := h
        apply (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_pos_of_lt
          (Fintype.one_lt_card : 1 < Fintype.card K)).ne').mp
        rw [← map_pow,← map_pow,e,map_one,map_one]
      change r₀ g = 1
      apply AlgEquiv.ext
      intro x
      change r₀ g x = x
      by_contra h
      have hx : x ≠ 0 := by rintro rfl; exact h (map_zero _)
      have h1 := hg (ι x) ((V.valuation_le_one_iff _).mp (hu x hx).le)
      have h2 := hu _ (sub_ne_zero.mpr h)
      rw [map_sub,restricts] at h2
      exact h1.ne h2
    · exact isClosed_eq r₀.continuous continuous_const
  let r := QuotientGroup.lift N r₀.toMonoidHom hn
  have hr : Continuous r := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr r₀.continuous
  have hs : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := hsur y
    exact ⟨QuotientGroup.mk x,hx⟩
  refine ⟨r,⟨hr,hs,restricts,?_⟩,?_⟩
  · let W := (Subgroup.zpowers φ).comap r
    let H := W.topologicalClosure
    have hc : IsClosed (r '' (H : Set ((AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ N))) :=
      ((Subgroup.isClosed_topologicalClosure _).isCompact.image hr).isClosed
    have hz : (Subgroup.zpowers φ : Set (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) ⊆
        r '' (H : Set ((AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ N)) := by
      intro y hy
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨x,W.le_topologicalClosure hy,rfl⟩
    intro g
    obtain ⟨x,hx,he⟩ := closure_minimal hz hc (hdense (r g))
    have hm : x⁻¹*g ∈ H := by
      apply W.le_topologicalClosure
      change r (x⁻¹*g) ∈ Subgroup.zpowers φ
      rw [map_mul,map_inv,he,inv_mul_cancel]
      exact Subgroup.one_mem _
    have hg : g ∈ H := by simpa using H.mul_mem hx hm
    apply closure_mono _ (show g ∈ closure (W : Set _) from hg)
    rintro a ⟨n,hn'⟩
    exact ⟨n,hn'.symm⟩
  · intro t ht
    apply MonoidHom.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    apply AlgEquiv.ext
    intro y
    exact ι.injective ((ht.2.2.1 g y).trans (restricts g y).symm)
