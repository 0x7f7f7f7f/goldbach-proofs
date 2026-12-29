import Mathlib

theorem Conjectures.Bsd.DeltaMinAssociatedPrimesApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ Module.annihilator (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin ∧ (∀ p ∈ associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin), p ≠ ⊥ ∧ Δmin ≤ p ∧ p.IsMaximal ∧ ∃ x : (NumberField.RingOfIntegers K ⧸ Δmin), x ≠ 0 ∧ p = ((⊥ : Submodule (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)).colon {x}).radical) ∧ (∀ p : Ideal (NumberField.RingOfIntegers K), p.IsPrime → p ≠ ⊥ → (p ∈ associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin ≤ p)) ∧ associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.minimalPrimes ∧ {f : NumberField.RingOfIntegers K | ∃ x : (NumberField.RingOfIntegers K ⧸ Δmin), x ≠ 0 ∧ f • x = 0} = ⋃ p ∈ associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin), (p : Set (NumberField.RingOfIntegers K)))) := by
  intro K fld nf dec E ell fg D
  have hD : D ≠ ⊥ := by
    apply finprod_ne_zero
    exact fun v => pow_ne_zero _ v.ne_bot
  let R := NumberField.RingOfIntegers K
  have ann : Module.annihilator R (R ⧸ D) = D := Ideal.annihilator_quotient
  have contains {p : Ideal R} (hp : p ∈ associatedPrimes R (R ⧸ D)) : D ≤ p :=
    ann.ge.trans (Submodule.annihilator_top.symm.le.trans (IsAssociatedPrime.annihilator_le hp))
  have nz {p : Ideal R} (le : D ≤ p) : p ≠ ⊥ := fun e => hD (bot_unique (le.trans e.le))
  have mini {p : Ideal R} (hp : p.IsPrime) (le : D ≤ p) : p ∈ D.minimalPrimes := by
    refine ⟨⟨hp,le⟩,?_⟩
    intro q hq e
    exact ((hq.1.isMaximal (nz hq.2)).eq_of_le hp.ne_top e).ge
  have sub : D.minimalPrimes ⊆ associatedPrimes R (R ⧸ D) := by
    have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ D)
    rwa [ann] at h
  refine ⟨hD, Ideal.finiteQuotientOfFreeOfNeBot D hD, (Ideal.absNorm_apply D).symm,
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD), ann, ?_, ?_, ?_,
    (biUnion_associatedPrimes_eq_zero_divisors R (R ⧸ D)).symm⟩
  · intro p hp
    have le := contains hp
    obtain ⟨pr,x,hx⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hp)
    refine ⟨nz le,le,pr.isMaximal (nz le),x,?_,by rw [← hx,pr.radical]⟩
    intro e
    apply (Ideal.ne_top_iff_one p).mp pr.ne_top
    rw [hx,Submodule.mem_colon_singleton,e,smul_zero]
    exact zero_mem _
  · intro p hp _
    exact ⟨contains,fun h => sub (mini hp h)⟩
  · exact Set.Subset.antisymm (fun _ h => mini (IsAssociatedPrime.isPrime h) (contains h)) sub
