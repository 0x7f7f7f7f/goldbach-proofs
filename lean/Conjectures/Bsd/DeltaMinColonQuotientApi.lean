import Mathlib

theorem Conjectures.Bsd.DeltaMinColonQuotientApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ Submodule.colon Δmin ↑J ∧ Submodule.colon Δmin ↑J ≠ ⊥ ∧ J * Submodule.colon Δmin ↑J ≤ Δmin ∧ (Submodule.colon Δmin ↑J = ⊤ ↔ J ≤ Δmin) ∧ (∀ x : NumberField.RingOfIntegers K, x ∈ Submodule.colon Δmin ↑J ↔ ∀ y ∈ J, x * y ∈ Δmin) ∧ Ideal.absNorm (Submodule.colon Δmin ↑J) ∣ Ideal.absNorm Δmin ∧ Ideal.absNorm (Submodule.colon Δmin ↑J) ≤ Ideal.absNorm Δmin ∧ (Ideal.absNorm (Submodule.colon Δmin ↑J) = Ideal.absNorm Δmin ↔ Submodule.colon Δmin ↑J = Δmin)) ∧ (∀ J₁ J₂ : Ideal (NumberField.RingOfIntegers K), J₁ ≤ J₂ → Submodule.colon Δmin ↑J₂ ≤ Submodule.colon Δmin ↑J₁) ∧ (∀ J K : Ideal (NumberField.RingOfIntegers K), Submodule.colon Δmin ↑(J ⊔ K) = Submodule.colon Δmin ↑J ⊓ Submodule.colon Δmin ↑K) ∧ Submodule.colon Δmin ↑(⊤ : Ideal (NumberField.RingOfIntegers K)) = Δmin ∧ Submodule.colon Δmin ↑(⊥ : Ideal (NumberField.RingOfIntegers K)) = ⊤ ∧ Submodule.colon Δmin ↑Δmin = ⊤ ∧ ∀ x r : NumberField.RingOfIntegers K, r ∈ Submodule.colon Δmin ↑(Ideal.span {x}) ↔ r * x ∈ Δmin) := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  have hpos : 0 < Ideal.absNorm Δmin :=
    Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hmem : ∀ (J : Ideal (NumberField.RingOfIntegers K)) (x : NumberField.RingOfIntegers K),
      x ∈ Submodule.colon Δmin ↑J ↔ ∀ y ∈ J, x * y ∈ Δmin := by
    intro J x
    rw [Submodule.mem_colon]
    exact forall_congr' fun y => forall_congr' fun _ => by rw [smul_eq_mul]
  refine ⟨hbot, fun J => ?_, fun J₁ J₂ h => ?_, fun J K => ?_, ?_, ?_, ?_,
    fun x r => Ideal.mem_colon_span_singleton⟩
  · have hle : Δmin ≤ Submodule.colon Δmin ↑J := Ideal.le_colon
    have hnebot : Submodule.colon Δmin ↑J ≠ ⊥ := by
      intro h
      apply hbot
      exact le_antisymm (h.symm ▸ hle) bot_le
    have hmul : J * Submodule.colon Δmin ↑J ≤ Δmin := by
      rw [Ideal.mul_le]
      intro y hy x hx
      have h := (hmem J x).mp hx y hy
      rwa [mul_comm] at h
    have htop : Submodule.colon Δmin ↑J = ⊤ ↔ J ≤ Δmin :=
      Submodule.colon_eq_top_iff_le
    obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
    have hfactor : Ideal.absNorm Δmin = Ideal.absNorm (Submodule.colon Δmin ↑J) * Ideal.absNorm I := by
      conv_lhs => rw [hI]
      rw [map_mul]
    have hdvd : Ideal.absNorm (Submodule.colon Δmin ↑J) ∣ Ideal.absNorm Δmin :=
      ⟨Ideal.absNorm I, hfactor⟩
    have hnormle : Ideal.absNorm (Submodule.colon Δmin ↑J) ≤ Ideal.absNorm Δmin :=
      Nat.le_of_dvd hpos hdvd
    have heq : Ideal.absNorm (Submodule.colon Δmin ↑J) = Ideal.absNorm Δmin ↔ Submodule.colon Δmin ↑J = Δmin := by
      constructor
      · intro h
        have hcpos : 0 < Ideal.absNorm (Submodule.colon Δmin ↑J) := by
          rw [h]; exact hpos
        have hmul2 : Ideal.absNorm (Submodule.colon Δmin ↑J) * Ideal.absNorm I =
            Ideal.absNorm (Submodule.colon Δmin ↑J) * 1 := by
          rw [← hfactor, ← h, mul_one]
        have hI1 : Ideal.absNorm I = 1 := Nat.mul_left_cancel hcpos hmul2
        have hItop : I = ⊤ := Ideal.absNorm_eq_one_iff.mp hI1
        conv_rhs => rw [hI, hItop]
        simp
      · intro h
        rw [h]
    exact ⟨hle, hnebot, hmul, htop, fun x => hmem J x, hdvd, hnormle, heq⟩
  · exact Submodule.colon_mono le_rfl (fun x hx => h hx)
  · ext r
    constructor
    · intro hr
      constructor
      · refine (hmem J r).mpr fun y hy => ?_
        refine (hmem (J ⊔ K) r).mp hr y ?_
        exact Submodule.mem_sup.mpr ⟨y, hy, 0, K.zero_mem, by simp⟩
      · refine (hmem K r).mpr fun y hy => ?_
        refine (hmem (J ⊔ K) r).mp hr y ?_
        exact Submodule.mem_sup.mpr ⟨0, J.zero_mem, y, hy, by simp⟩
    · intro hr
      obtain ⟨hrJ, hrK⟩ := hr
      refine (hmem (J ⊔ K) r).mpr fun w hw => ?_
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hw
      rw [← hyz, mul_add]
      have hsum : r * y + r * z ∈ Δmin ⊔ Δmin :=
        Submodule.mem_sup.mpr ⟨r * y, (hmem J r).mp hrJ y hy,
          r * z, (hmem K r).mp hrK z hz, rfl⟩
      simpa using hsum
  · have hcoe : ((⊤ : Ideal (NumberField.RingOfIntegers K)) : Set (NumberField.RingOfIntegers K)) = Set.univ := by
      ext x
      simp
    rw [hcoe, Submodule.colon_univ]
  · exact Submodule.colon_bot
  · exact Submodule.colon_eq_top_iff_le.mpr le_rfl
