import Mathlib

theorem Conjectures.Bsd.DeltaMinDivisibleQuotientApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin ≠ ⊥ ∧ (∀ x : K ⧸ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin, ∀ a : NumberField.RingOfIntegers K, a ≠ 0 → ∃ y : K ⧸ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin, a • y = x) ∧ (∀ x : K ⧸ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin, ∃ a : NumberField.RingOfIntegers K, a ≠ 0 ∧ a • x = 0) ∧ (∀ x : K ⧸ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin, ∃ J : Ideal (NumberField.RingOfIntegers K), J ≠ ⊥ ∧ ∀ r ∈ J, r • x = 0) ∧ (∀ x : K ⧸ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin, ∃ b ∈ Δmin, ∃ c : NumberField.RingOfIntegers K, c ≠ 0 ∧ x = Submodule.Quotient.mk (algebraMap (NumberField.RingOfIntegers K) K b / algebraMap (NumberField.RingOfIntegers K) K c)) ∧ (∀ a : NumberField.RingOfIntegers K, a ≠ 0 → ∀ x : K ⧸ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin, a • x = 0 ↔ ∃ b ∈ Δmin, x = Submodule.Quotient.mk (algebraMap (NumberField.RingOfIntegers K) K b / algebraMap (NumberField.RingOfIntegers K) K a)) ∧ Module.IsTorsion (NumberField.RingOfIntegers K) (K ⧸ Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin))) := by
  intro K fld nf dec E ell fg D
  have hD : D ≠ ⊥ := by
    apply finprod_ne_zero
    exact fun v => pow_ne_zero _ v.ne_bot
  let R := NumberField.RingOfIntegers K
  let J := Submodule.map (Algebra.linearMap R K) D
  let mk := Submodule.Quotient.mk (p:=J)
  let f := algebraMap R K
  have nz (a : R) (ha : a ≠ 0) : f a ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective R K)).mpr ha
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have rep (x : K ⧸ J) : ∃ b ∈ D, ∃ c : R, c ≠ 0 ∧ x = mk (f b / f c) := by
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective J x
    obtain ⟨a,c,hc,rfl⟩ := IsFractionRing.div_surjective R z
    refine ⟨a*u, D.mul_mem_left _ hu,c*u,mul_ne_zero (nonZeroDivisors.ne_zero hc) nu,?_⟩
    rw [map_mul,map_mul,mul_div_mul_right _ _ (nz _ nu)]
  have iff' (a : R) (ha : a ≠ 0) (x : K ⧸ J) :
      a • x = 0 ↔ ∃ b ∈ D, x = mk (f b / f a) := by
    constructor
    · obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective J x
      rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero,Algebra.smul_def]
      rintro ⟨b,hb,e⟩
      refine ⟨b,hb,?_⟩
      change f b = f a * z at e
      rw [e,mul_div_cancel_left₀ _ (nz _ ha)]
    · rintro ⟨b,hb,rfl⟩
      unfold mk
      rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero,Algebra.smul_def]
      change f a * (f b / f a) ∈ J
      rw [mul_div_cancel₀ _ (nz a ha)]
      exact ⟨b,hb,rfl⟩
  have tor (x : K ⧸ J) : ∃ a : R, a ≠ 0 ∧ a • x = 0 := by
    obtain ⟨b,hb,a,ha,e⟩ := rep x
    exact ⟨a,ha,(iff' a ha x).mpr ⟨b,hb,e⟩⟩
  refine ⟨hD,Ideal.finiteQuotientOfFreeOfNeBot D hD,(Ideal.absNorm_apply D).symm,
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD),?_,?_,tor,?_,rep,iff',?_⟩
  · intro he
    have t : f u ∈ J := ⟨u,hu,rfl⟩
    rw [show J = ⊥ from he,Submodule.mem_bot] at t
    exact nz _ nu t
  · intro x a ha
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective J x
    refine ⟨mk (z/f a),?_⟩
    unfold mk
    rw [← Submodule.Quotient.mk_smul,Algebra.smul_def,mul_div_cancel₀ _ (nz a ha)]
  · intro x
    obtain ⟨a,ha,hx⟩ := tor x
    refine ⟨Ideal.span {a},mt Ideal.span_singleton_eq_bot.mp ha,?_⟩
    intro r hr
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [mul_comm,mul_smul,hx,smul_zero]
  · intro x
    obtain ⟨a,ha,hx⟩ := tor x
    exact ⟨⟨a,mem_nonZeroDivisors_of_ne_zero ha⟩,hx⟩
