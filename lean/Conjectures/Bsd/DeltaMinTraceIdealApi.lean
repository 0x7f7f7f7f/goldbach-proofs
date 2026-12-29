import Mathlib

theorem Conjectures.Bsd.DeltaMinTraceIdealApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ ∃ t : ℕ, 0 < t ∧ (∀ a ∈ Δmin, (t : ℤ) ∣ Algebra.trace ℤ (NumberField.RingOfIntegers K) a) ∧ (∃ a ∈ Δmin, Algebra.trace ℤ (NumberField.RingOfIntegers K) a = (t : ℤ)) ∧ (∀ s : ℕ, (∀ a ∈ Δmin, (s : ℤ) ∣ Algebra.trace ℤ (NumberField.RingOfIntegers K) a) → s ∣ t) ∧ (∀ n : ℤ, (∃ a ∈ Δmin, Algebra.trace ℤ (NumberField.RingOfIntegers K) a = n) ↔ (t : ℤ) ∣ n) ∧ t ∣ Module.finrank ℤ (NumberField.RingOfIntegers K) * Δmin.absNorm ∧ t ≤ Module.finrank ℤ (NumberField.RingOfIntegers K) * Δmin.absNorm) := by
  classical
  intro K _ _ _ E _ _ Δmin
  have key0 : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key0 _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  haveI : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm := by
    haveI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  refine ⟨hbot, inferInstance, hcard, ?_⟩
  set d : ℕ := Module.finrank ℤ (NumberField.RingOfIntegers K) with hd
  have hdpos : 0 < d := Module.finrank_pos
  obtain ⟨a0, ha0mem, ha0ne⟩ : ∃ a ∈ Δmin, a ≠ 0 := by
    by_contra h
    push_neg at h
    apply hbot
    ext x
    constructor
    · intro hx
      rw [h x hx]
      exact Submodule.zero_mem _
    · intro hx
      have hx0 : x = 0 := by simpa using hx
      rw [hx0]
      exact Submodule.zero_mem _
  have hchar0 : ∀ M : Matrix (Fin d) (Fin d) ℤ,
      M.charpoly.coeff 0 = (-1) ^ d * M.det := by
    intro M
    have heval : M.charpoly.coeff 0 = M.charpoly.eval 0 :=
      Polynomial.coeff_zero_eq_eval_zero _
    rw [heval]
    have heval2 : M.charpoly.eval 0 =
        (Polynomial.evalRingHom (0 : ℤ)) M.charmatrix.det := by
      rw [Matrix.charpoly]
      rfl
    rw [heval2, RingHom.map_det]
    have h1 : M.charmatrix.map (Polynomial.evalRingHom (0 : ℤ)) = -M := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, h]
    have h2 : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix M.charmatrix =
        M.charmatrix.map (Polynomial.evalRingHom (0 : ℤ)) := rfl
    rw [h2, h1, Matrix.det_neg]
    simp only [Fintype.card_fin]
  set f : (NumberField.RingOfIntegers K) →ₗ[ℤ] (NumberField.RingOfIntegers K) := Algebra.lmul ℤ (NumberField.RingOfIntegers K) a0 with hf
  set p : Polynomial ℤ := LinearMap.charpoly f with hp
  have hdeg : p.natDegree = d := LinearMap.charpoly_natDegree f
  have haeval : Polynomial.aeval a0 p = 0 := Algebra.aeval_self_charpoly_lmul a0
  set b : Module.Basis (Fin d) ℤ (NumberField.RingOfIntegers K) := Module.finBasis ℤ (NumberField.RingOfIntegers K) with hb
  have hpm : p = (LinearMap.toMatrix b b f).charpoly := by
    rw [hp, ← LinearMap.charpoly_toMatrix f b]
  have hcoeff0 : p.coeff 0 = (-1) ^ d * Algebra.norm ℤ a0 := by
    rw [hpm, hchar0, LinearMap.det_toMatrix, hf, ← Algebra.norm_apply]
  have hcoeff0ne : p.coeff 0 ≠ 0 := by
    rw [hcoeff0]
    exact mul_ne_zero (pow_ne_zero d (by norm_num))
      (fun h => ha0ne ((Algebra.norm_eq_zero_iff).mp h))
  set q : NumberField.RingOfIntegers K := ∑ i ∈ Finset.range d, p.coeff (i + 1) • a0 ^ i with hq
  have haq : a0 * q = - algebraMap ℤ (NumberField.RingOfIntegers K) (p.coeff 0) := by
    have hsum : Polynomial.aeval a0 p =
        a0 * q + p.coeff 0 • (1 : NumberField.RingOfIntegers K) := by
      rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ']
      congr 1
      · rw [hq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [pow_succ', zsmul_eq_mul]
        ring
      · simp
    rw [haeval] at hsum
    have h3 : a0 * q = - (p.coeff 0 • (1 : NumberField.RingOfIntegers K)) :=
      by
        simp only [zsmul_eq_mul, mul_one] at hsum ⊢
        linear_combination -hsum
    rw [h3]
    congr 1
    simp [Algebra.algebraMap_eq_smul_one]
  have hcmem : a0 * q ∈ Δmin := Ideal.mul_mem_right q Δmin ha0mem
  have htracec : Algebra.trace ℤ (NumberField.RingOfIntegers K) (a0 * q) ≠ 0 := by
    rw [haq]
    simp only [map_neg, Algebra.trace_algebraMap, nsmul_eq_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hdpos.ne') hcoeff0ne)
  set S : Submodule ℤ ℤ :=
    Submodule.map (Algebra.trace ℤ (NumberField.RingOfIntegers K)) (Submodule.restrictScalars ℤ Δmin) with hS
  have hSne : S ≠ ⊥ := by
    intro hSeq
    have hmem : Algebra.trace ℤ (NumberField.RingOfIntegers K) (a0 * q) ∈ S :=
      Submodule.mem_map.mpr ⟨a0 * q, hcmem, rfl⟩
    rw [hSeq] at hmem
    exact htracec (by simpa using hmem)
  set g : ℤ := Submodule.IsPrincipal.generator S with hg
  have hspan : Submodule.span ℤ {g} = S :=
    Submodule.IsPrincipal.span_singleton_generator S
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hSne
    rw [← hspan, hg0]
    simp
  refine ⟨g.natAbs, Int.natAbs_pos.mpr hg0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hmem : Algebra.trace ℤ (NumberField.RingOfIntegers K) a ∈ S := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
    rw [← hspan] at hmem
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
    exact Int.natAbs_dvd.mpr ⟨k, by rw [← hk]; simp [smul_eq_mul, mul_comm]⟩
  · have hgmem : g ∈ S := by
      rw [← hspan]
      exact Submodule.subset_span rfl
    obtain ⟨a, ha, hta⟩ := Submodule.mem_map.mp hgmem
    by_cases hgnn : 0 ≤ g
    · exact ⟨a, ha, by rw [hta]; simp [Int.natAbs_of_nonneg hgnn]⟩
    · refine ⟨-a, neg_mem ha, ?_⟩
      rw [map_neg, hta]
      simp [abs_of_nonpos (le_of_lt (lt_of_not_ge hgnn))]
  · intro s hs
    have hgmem : g ∈ S := by
      rw [← hspan]
      exact Submodule.subset_span rfl
    obtain ⟨a, ha, hta⟩ := Submodule.mem_map.mp hgmem
    have hdvd : (s : ℤ) ∣ g := hta ▸ hs a ha
    have hdvd2 : (s : ℤ) ∣ (g.natAbs : ℤ) := Int.dvd_natAbs.mpr hdvd
    exact Int.natCast_dvd_natCast.mp hdvd2
  · intro n
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hmem : Algebra.trace ℤ (NumberField.RingOfIntegers K) a ∈ S := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
      rw [← hspan] at hmem
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
      exact Int.natAbs_dvd.mpr ⟨k, by rw [← hk]; simp [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      have hgmem : g ∈ S := by
        rw [← hspan]
        exact Submodule.subset_span rfl
      obtain ⟨a, ha, hta⟩ := Submodule.mem_map.mp hgmem
      by_cases hgnn : 0 ≤ g
      · refine ⟨k • a, zsmul_mem ha k, ?_⟩
        rw [map_zsmul, hta]
        simp [Int.natAbs_of_nonneg hgnn, mul_comm]
      · refine ⟨k • (-a), zsmul_mem (neg_mem ha) k, ?_⟩
        rw [map_zsmul, map_neg, hta]
        simp [abs_of_nonpos (le_of_lt (lt_of_not_ge hgnn)), mul_comm]
  · have habspos : 0 < Δmin.absNorm := by
      rw [← hcard]
      exact Nat.card_pos
    have hquot : Δmin.absNorm • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) = 0 := by
      rw [← hcard]
      exact card_nsmul_eq_zero'
    have habsmem : (Δmin.absNorm : NumberField.RingOfIntegers K) ∈ Δmin := by
      have h2 : Δmin.absNorm • (1 : NumberField.RingOfIntegers K) ∈ Δmin := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa using hquot
      simpa using h2
    have hmem : Algebra.trace ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : NumberField.RingOfIntegers K) ∈ S :=
      Submodule.mem_map.mpr ⟨(Δmin.absNorm : NumberField.RingOfIntegers K), habsmem, rfl⟩
    rw [← hspan] at hmem
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
    have hdvd : g ∣ Algebra.trace ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : NumberField.RingOfIntegers K) :=
      ⟨k, by rw [← hk]; simp [smul_eq_mul, mul_comm]⟩
    have htraceabs : Algebra.trace ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : NumberField.RingOfIntegers K) =
        (d : ℤ) * (Δmin.absNorm : ℤ) := by
      have hcast : (Δmin.absNorm : NumberField.RingOfIntegers K) =
          algebraMap ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : ℤ) := by simp
      rw [hcast, Algebra.trace_algebraMap, nsmul_eq_mul]
    rw [htraceabs] at hdvd
    have hdvd2 : (g.natAbs : ℤ) ∣ (d : ℤ) * (Δmin.absNorm : ℤ) :=
      Int.natAbs_dvd.mpr hdvd
    have hdvd3 : g.natAbs ∣ d * Δmin.absNorm := by
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd2)
    exact hdvd3
  · have habspos : 0 < Δmin.absNorm := by
      rw [← hcard]
      exact Nat.card_pos
    have hquot : Δmin.absNorm • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) = 0 := by
      rw [← hcard]
      exact card_nsmul_eq_zero'
    have habsmem : (Δmin.absNorm : NumberField.RingOfIntegers K) ∈ Δmin := by
      have h2 : Δmin.absNorm • (1 : NumberField.RingOfIntegers K) ∈ Δmin := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa using hquot
      simpa using h2
    have hmem : Algebra.trace ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : NumberField.RingOfIntegers K) ∈ S :=
      Submodule.mem_map.mpr ⟨(Δmin.absNorm : NumberField.RingOfIntegers K), habsmem, rfl⟩
    rw [← hspan] at hmem
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
    have hdvd : g ∣ Algebra.trace ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : NumberField.RingOfIntegers K) :=
      ⟨k, by rw [← hk]; simp [smul_eq_mul, mul_comm]⟩
    have htraceabs : Algebra.trace ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : NumberField.RingOfIntegers K) =
        (d : ℤ) * (Δmin.absNorm : ℤ) := by
      have hcast : (Δmin.absNorm : NumberField.RingOfIntegers K) =
          algebraMap ℤ (NumberField.RingOfIntegers K) (Δmin.absNorm : ℤ) := by simp
      rw [hcast, Algebra.trace_algebraMap, nsmul_eq_mul]
    rw [htraceabs] at hdvd
    have hdvd2 : (g.natAbs : ℤ) ∣ (d : ℤ) * (Δmin.absNorm : ℤ) :=
      Int.natAbs_dvd.mpr hdvd
    have hdvd3 : g.natAbs ∣ d * Δmin.absNorm := by
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd2)
    exact Nat.le_of_dvd (Nat.mul_pos hdpos habspos) hdvd3
