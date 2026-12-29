import Mathlib

theorem Conjectures.Bsd.DeltaMinHeightApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ ringKrullDim (NumberField.RingOfIntegers K) ≤ 1 ∧ (Δmin.height = ⊤ ↔ Δmin = ⊤) ∧ (Δmin = ⊤ ∨ Δmin.height = 1) ∧ (∀ p : Ideal (NumberField.RingOfIntegers K), p.IsPrime → Δmin ≤ p → p.height = 1) ∧ (∀ p ∈ Δmin.minimalPrimes, p.height = 1) ∧ (∀ p : Ideal (NumberField.RingOfIntegers K), p.IsPrime → p ≠ ⊥ → p.height = 1))) := by
  intro K fld nf dec E ell fg D
  have hD : D ≠ ⊥ := by
    apply finprod_ne_zero
    exact fun v => pow_ne_zero _ v.ne_bot
  have dim : ringKrullDim (NumberField.RingOfIntegers K) ≤ 1 := by
    simpa using (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 (NumberField.RingOfIntegers K)))
  have high (I : Ideal (NumberField.RingOfIntegers K)) (a : I ≠ ⊤) (b : I ≠ ⊥) : I.height = 1 := by
    apply le_antisymm
    · apply WithBot.coe_le_coe.mp
      exact (Ideal.height_le_ringKrullDim_of_ne_top a).trans dim
    exact Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp b)
  have cover (p : Ideal (NumberField.RingOfIntegers K)) (h : p.IsPrime) (u : D ≤ p) : p.height = 1 :=
    high p h.ne_top (ne_bot_of_le_ne_bot hD u)
  refine ⟨hD,Ideal.finiteQuotientOfFreeOfNeBot D hD,(Ideal.absNorm_apply D).symm,
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD),dim,?_,or_iff_not_imp_left.mpr (fun h => high D h hD),
    cover,fun p h => cover p h.1.1 h.1.2,fun p h => high p h.ne_top⟩
  constructor
  · intro h
    by_contra hn
    exact Ideal.height_ne_top hn h
  intro h
  rw [h,Ideal.height_top]
