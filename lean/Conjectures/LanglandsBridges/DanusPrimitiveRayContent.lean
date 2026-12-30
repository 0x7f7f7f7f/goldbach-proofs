import Mathlib

theorem Conjectures.LanglandsBridges.DanusPrimitiveRayContent : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I]
      (A B : Matrix I I (Polynomial k)) (F : Polynomial k) (a : ℕ)
      (p : I → Polynomial k), F ≠ 0 → B * A = F^(2*a) • (1 : Matrix I I (Polynomial k)) →
      Ideal.span (Set.range p) = ⊤ →
      let J := Ideal.span (Set.range (A.mulVec p))
      F^(2*a) ∈ J ∧ (∀ U : Matrix I I (Polynomial k), IsUnit U →
        Ideal.span (Set.range ((U*A).mulVec p)) = J) ∧
        Module.finrank k (Polynomial k ⧸ J) ≤ 2*a*F.natDegree) := by
  classical
  intro k I _ _ _ A B F a p hF hBA hp J
  have hspan_le : ∀ (M : Matrix I I (Polynomial k)) (v : I → Polynomial k),
      Ideal.span (Set.range (M.mulVec v)) ≤ Ideal.span (Set.range v) := by
    intro M v
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change ∑ j, M i j * v j ∈ Ideal.span (Set.range v)
    exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ (M i j) (Ideal.subset_span ⟨j, rfl⟩)
  have hFmem : F ^ (2 * a) ∈ J := by
    have h1 : (1 : Polynomial k) ∈ Ideal.span (Set.range p) := by
      rw [hp]
      trivial
    obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    have hmul : ∀ i, F ^ (2 * a) * p i ∈ J := by
      intro i
      have hvec : (B.mulVec (A.mulVec p)) i = F ^ (2 * a) * p i := by
        rw [Matrix.mulVec_mulVec, hBA, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
      rw [← hvec]
      exact hspan_le B (A.mulVec p) (Ideal.subset_span ⟨i, rfl⟩)
    have hsum : ∑ i, q i * (F ^ (2 * a) * p i) = F ^ (2 * a) := by
      calc ∑ i, q i * (F ^ (2 * a) * p i)
          = ∑ i, F ^ (2 * a) * (q i * p i) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = F ^ (2 * a) * ∑ i, q i * p i := by rw [Finset.mul_sum]
        _ = F ^ (2 * a) * 1 := by
              rw [show (∑ i, q i * p i) = 1 by simpa [smul_eq_mul] using hq]
        _ = F ^ (2 * a) := mul_one _
    rw [← hsum]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (q i) (hmul i)
  refine ⟨hFmem, ?_, ?_⟩
  · intro U hU
    apply le_antisymm
    · rw [← Matrix.mulVec_mulVec]
      exact hspan_le U (A.mulVec p)
    · obtain ⟨u, rfl⟩ := hU
      have hA : A.mulVec p = (↑u⁻¹ : Matrix I I (Polynomial k)).mulVec
          (((↑u : Matrix I I (Polynomial k)) * A).mulVec p) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      change Ideal.span (Set.range (A.mulVec p)) ≤ _
      rw [hA]
      exact hspan_le (↑u⁻¹ : Matrix I I (Polynomial k))
        (((↑u : Matrix I I (Polynomial k)) * A).mulVec p)
  · have hGne : F ^ (2 * a) ≠ 0 := pow_ne_zero _ hF
    have hle : Ideal.span {F ^ (2 * a)} ≤ J :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hFmem)
    let hpb := AdjoinRoot.powerBasis hGne
    have : Module.Finite k (AdjoinRoot (F ^ (2 * a))) := hpb.finite
    let f : (Polynomial k ⧸ Ideal.span {F ^ (2 * a)}) →ₗ[k] (Polynomial k ⧸ J) :=
      (Submodule.factor hle).restrictScalars k
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩
    calc Module.finrank k (Polynomial k ⧸ J)
        ≤ Module.finrank k (AdjoinRoot (F ^ (2 * a))) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = hpb.dim := hpb.finrank
      _ = (F ^ (2 * a)).natDegree := AdjoinRoot.powerBasis_dim hGne
      _ = 2 * a * F.natDegree := Polynomial.natDegree_pow F (2 * a)
