import Mathlib

theorem Conjectures.Bsd.DeltaMinUnitCoprimeApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ (∀ a : NumberField.RingOfIntegers K, IsUnit (Ideal.Quotient.mk Δmin a) ↔ IsCoprime (Ideal.span {a}) Δmin) ∧ (∀ a : NumberField.RingOfIntegers K, IsUnit (Ideal.Quotient.mk Δmin a) → ∃ b : NumberField.RingOfIntegers K, a * b - 1 ∈ Δmin ∧ (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → Δmin ≤ P → a ∉ P)) ∧ (∀ u : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ, ∃ a b : NumberField.RingOfIntegers K, Ideal.Quotient.mk Δmin a = (u : NumberField.RingOfIntegers K ⧸ Δmin) ∧ Ideal.Quotient.mk Δmin b = ((u⁻¹ : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ) : NumberField.RingOfIntegers K ⧸ Δmin) ∧ a * b - 1 ∈ Δmin ∧ IsCoprime (Ideal.span {a}) Δmin))) := by
  intro K fld nf dec E ell fg D
  have hD : D ≠ ⊥ := by
    apply finprod_ne_zero
    exact fun v => pow_ne_zero _ v.ne_bot
  let f := Ideal.Quotient.mk D
  have s : Function.Surjective f := Ideal.Quotient.mk_surjective
  have k : Ideal.comap f ⊥ = D := Ideal.mk_ker
  have i := Ideal.comap_injective_of_surjective f s
  have cp (a : NumberField.RingOfIntegers K) :
      IsUnit (f a) ↔ IsCoprime (Ideal.span {a}) D := by
    rw [← Ideal.span_singleton_eq_top,Ideal.isCoprime_iff_sup_eq,
      ← Set.image_singleton,← Ideal.map_span,← i.eq_iff,Ideal.comap_map_of_surjective f s,
      k,Ideal.comap_top]
  have inv (a b : NumberField.RingOfIntegers K) (h : f a * f b = 1) :
      a * b - 1 ∈ D := Ideal.Quotient.eq.mp (by rw [map_mul,map_one]; exact h)
  refine ⟨hD,Ideal.finiteQuotientOfFreeOfNeBot _ hD,?_,cp,?_,?_⟩
  · rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  · intro a h
    obtain ⟨u,hu⟩ := h
    obtain ⟨b,hb⟩ := s (↑u⁻¹)
    change ↑u = f a at hu
    refine ⟨b,inv a b (by rw [hb,← hu];simp),?_⟩
    intro P hP le ha
    have m := Ideal.isCoprime_iff_sup_eq.mp ((cp a).mp (hu ▸ u.isUnit))
    exact hP.ne_top (top_unique (m ▸ sup_le ((Ideal.span_singleton_le_iff_mem P).mpr ha) le))
  · intro u
    obtain ⟨a,ha⟩ := s (↑u)
    obtain ⟨b,hb⟩ := s (↑u⁻¹)
    exact ⟨a,b,ha,hb,inv a b (by rw [ha,hb];simp),(cp a).mp (ha.symm ▸ u.isUnit)⟩
