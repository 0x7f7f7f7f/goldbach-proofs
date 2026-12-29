import Mathlib

theorem Conjectures.Liuxiv.DvrTameValues : (∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Fintype (IsLocalRing.ResidueField R)] (π : R), Irreducible π →
  ∀ p : Kˣ, p.val = algebraMap R K π →
  let k := IsLocalRing.ResidueField R
  let inc := Units.map (algebraMap R K).toMonoidHom
  let red := Units.map (IsLocalRing.residue R).toMonoidHom
  ∃ h : Kˣ →* Multiplicative ℤ × kˣ, Function.Surjective h ∧
    h p = (Multiplicative.ofAdd 1, 1) ∧ (∀ u, h (inc u) = (1, red u)) ∧
    (∀ x, h x = 1 ↔ ∃ a : R, x.val = algebraMap R K (1 + π * a)) ∧
    ∀ χ : Kˣ →* ℂˣ, h.ker ≤ χ.ker →
      ∃ ζ : ℂˣ, ζ ^ (Fintype.card k - 1) = 1 ∧
        Set.range χ = Set.range (fun z : ℤ × ℤ => χ p ^ z.1 * ζ ^ z.2) ∧
        let F := IntermediateField.adjoin ℚ ({(χ p).val} : Set ℂ)
        ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧
          Module.finrank F L ≤ Fintype.card k - 1 ∧ ∀ x, (χ x).val ∈ L) := by
  intro R K _ _ _ _ _ _ _ π hπ p hp k inc red
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hinc_inj : Function.Injective inc := by
    intro u₁ u₂ h
    ext
    exact hinj (congrArg Units.val h)
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} := hπ.maximalIdeal_eq
  have hπ_mem : π ∈ IsLocalRing.maximalIdeal R := by
    rw [hmax]
    exact Ideal.subset_span (Set.mem_singleton π)
  have hred_surj : Function.Surjective red := by
    intro v
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective v.val
    have hr_not_mem : r ∉ IsLocalRing.maximalIdeal R := by
      intro hmem
      have : IsLocalRing.residue R r = 0 := (IsLocalRing.residue_eq_zero_iff r).2 hmem
      rw [hr] at this
      exact v.ne_zero this
    have hunit : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp hr_not_mem
    refine ⟨hunit.unit, ?_⟩
    ext
    exact hr
  have hdecomp : ∀ x : Kˣ, ∃ (n : ℤ) (u : Rˣ), x = p ^ n * inc u := by
    intro x
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors R) x.val
    have hs_ne : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.property
    have ha_ne : a ≠ 0 := by
      intro ha
      have : x.val * algebraMap R K (s : R) = 0 := by
        simpa [ha] using has
      have hsK : algebraMap R K (s : R) ≠ 0 := fun h0 => hs_ne (hinj (by simpa using h0))
      exact x.ne_zero ((mul_eq_zero.mp this).resolve_right hsK)
    obtain ⟨m₁, u₁, hu₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_ne hπ
    obtain ⟨m₂, u₂, hu₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs_ne hπ
    refine ⟨(m₁ : ℤ) - m₂, u₁ * u₂⁻¹, ?_⟩
    apply Units.ext
    have h1 : algebraMap R K a = (inc u₁).val * p.val ^ m₁ := by
      simp [hu₁, inc, hp]
    have h2 : algebraMap R K (s : R) = (inc u₂).val * p.val ^ m₂ := by
      simp [hu₂, inc, hp]
    have h3 : x.val * ((inc u₂).val * p.val ^ m₂) = (inc u₁).val * p.val ^ m₁ := by
      rw [← h1, ← h2]
      exact has
    have h4 : x = p ^ ((m₁ : ℤ) - m₂) * inc (u₁ * u₂⁻¹) := by
      apply Units.ext
      have hp_ne : p.val ≠ 0 := p.ne_zero
      have hu2_ne : (inc u₂).val ≠ 0 := (inc u₂).ne_zero
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [zpow_sub₀ hp_ne, zpow_natCast, zpow_natCast]
      field_simp [hp_ne, hu2_ne]
      linear_combination h3
    exact congrArg Units.val h4
  have huniq : ∀ (n₁ n₂ : ℤ) (u₁ u₂ : Rˣ),
      p ^ n₁ * inc u₁ = p ^ n₂ * inc u₂ → n₁ = n₂ ∧ u₁ = u₂ := by
    have hpos : ∀ (m : ℕ) (u : Rˣ), p ^ m = inc u → m = 0 := by
      intro m u h
      have hval : algebraMap R K (π ^ m) = algebraMap R K u.val := by
        have := congrArg Units.val h
        simpa [hp, inc] using this
      have hR : π ^ m = u.val := hinj hval
      by_contra hm
      have hunit : IsUnit (π ^ m) := hR ▸ u.isUnit
      have hπunit : IsUnit π := isUnit_of_dvd_unit (dvd_pow_self π hm) hunit
      exact hπ.not_isUnit hπunit
    intro n₁ n₂ u₁ u₂ heq
    have hsub : p ^ (n₁ - n₂) = inc (u₂ * u₁⁻¹) := by
      rw [zpow_sub, map_mul, map_inv]
      have := congrArg (fun t => t * (p ^ n₂)⁻¹ * (inc u₁)⁻¹) heq
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have hn : n₁ = n₂ := by
      rcases le_or_gt 0 (n₁ - n₂) with h0 | h0
      · lift n₁ - n₂ to ℕ using h0 with m hm
        have hsub' : p ^ m = inc (u₂ * u₁⁻¹) := by
          simpa [zpow_natCast] using hsub
        have := hpos m (u₂ * u₁⁻¹) hsub'
        omega
      · have h0' : 0 ≤ n₂ - n₁ := by omega
        lift n₂ - n₁ to ℕ using h0' with m hm
        have hinv : p ^ m = inc (u₁ * u₂⁻¹) := by
          have hsub' : (p ^ (n₁ - n₂))⁻¹ = (inc (u₂ * u₁⁻¹))⁻¹ := congrArg Inv.inv hsub
          rw [← zpow_neg, show -(n₁ - n₂) = (m : ℤ) by omega, zpow_natCast] at hsub'
          rw [← map_inv, mul_inv_rev, inv_inv] at hsub'
          exact hsub'
        have := hpos m (u₁ * u₂⁻¹) hinv
        omega
    refine ⟨hn, ?_⟩
    subst hn
    exact hinc_inj (mul_left_cancel heq)
  let h : Kˣ →* Multiplicative ℤ × kˣ :=
    { toFun := fun x =>
        let n := Classical.choose (hdecomp x)
        let u := Classical.choose (Classical.choose_spec (hdecomp x))
        (Multiplicative.ofAdd n, red u)
      map_one' := by
        let n1 := Classical.choose (hdecomp 1)
        let u1 := Classical.choose (Classical.choose_spec (hdecomp 1))
        have hspec : (1 : Kˣ) = p ^ n1 * inc u1 := Classical.choose_spec (Classical.choose_spec (hdecomp 1))
        have h1 : p ^ n1 * inc u1 = p ^ (0 : ℤ) * inc 1 := by
          simpa using hspec.symm
        obtain ⟨hn, hu⟩ := huniq _ _ _ _ h1
        change (Multiplicative.ofAdd n1, red u1) = (1, 1)
        simp [hn, hu]
      map_mul' := by
        intro x y
        let nx := Classical.choose (hdecomp x)
        let ux := Classical.choose (Classical.choose_spec (hdecomp x))
        have hx : x = p ^ nx * inc ux := Classical.choose_spec (Classical.choose_spec (hdecomp x))
        let ny := Classical.choose (hdecomp y)
        let uy := Classical.choose (Classical.choose_spec (hdecomp y))
        have hy : y = p ^ ny * inc uy := Classical.choose_spec (Classical.choose_spec (hdecomp y))
        let nxy := Classical.choose (hdecomp (x * y))
        let uxy := Classical.choose (Classical.choose_spec (hdecomp (x * y)))
        have hxy : x * y = p ^ nxy * inc uxy := Classical.choose_spec (Classical.choose_spec (hdecomp (x * y)))
        have hcomb : p ^ nxy * inc uxy = p ^ (nx + ny) * inc (ux * uy) := by
          rw [← hxy, hx, hy, zpow_add, map_mul]
          ac_rfl
        obtain ⟨hn, hu⟩ := huniq _ _ _ _ hcomb
        change (Multiplicative.ofAdd nxy, red uxy) =
          (Multiplicative.ofAdd nx * Multiplicative.ofAdd ny, red ux * red uy)
        simp [hn, hu, ofAdd_add] }
  have hval_eq : ∀ (n : ℤ) (u : Rˣ), h (p ^ n * inc u) = (Multiplicative.ofAdd n, red u) := by
    intro n u
    let n' := Classical.choose (hdecomp (p ^ n * inc u))
    let u' := Classical.choose (Classical.choose_spec (hdecomp (p ^ n * inc u)))
    have h' : p ^ n * inc u = p ^ n' * inc u' :=
      Classical.choose_spec (Classical.choose_spec (hdecomp (p ^ n * inc u)))
    obtain ⟨hn, hu⟩ := huniq _ _ _ _ h'.symm
    change (Multiplicative.ofAdd n', red u') = (Multiplicative.ofAdd n, red u)
    simp [hn, hu]
  have hp_map : h p = (Multiplicative.ofAdd 1, 1) := by
    simpa using hval_eq 1 1
  have hinc_map : ∀ u, h (inc u) = (1, red u) := by
    intro u
    simpa using hval_eq 0 u
  have hsurj : Function.Surjective h := by
    intro ⟨m, v⟩
    obtain ⟨u, hu⟩ := hred_surj v
    refine ⟨p ^ (Multiplicative.toAdd m) * inc u, ?_⟩
    rw [hval_eq, hu]
    simp
  have hker : ∀ x, h x = 1 ↔ ∃ a : R, x.val = algebraMap R K (1 + π * a) := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, u, rfl⟩ := hdecomp x
      rw [hval_eq] at hx
      have hn : n = 0 := by
        have := congrArg Prod.fst hx
        simpa using this
      have hru : red u = 1 := by
        have := congrArg Prod.snd hx
        simpa using this
      subst hn
      have hres : IsLocalRing.residue R (u.val - 1) = 0 := by
        have : IsLocalRing.residue R u.val = 1 := congrArg Units.val hru
        simp [map_sub, this]
      have hmem : u.val - 1 ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.residue_eq_zero_iff _).1 hres
      rw [hmax, Ideal.mem_span_singleton] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, ?_⟩
      have : u.val = 1 + π * a := by
        calc u.val = (u.val - 1) + 1 := by ring
        _ = π * a + 1 := by rw [ha]
        _ = 1 + π * a := by ring
      simp [inc, this]
    · rintro ⟨a, ha⟩
      have hpa_mem : π * a ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.maximalIdeal R).mul_mem_right a hπ_mem
      have hnot_mem : 1 + π * a ∉ IsLocalRing.maximalIdeal R := by
        intro hmem
        have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          have := (IsLocalRing.maximalIdeal R).sub_mem hmem hpa_mem
          simpa using this
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          ((Ideal.eq_top_iff_one _).2 h1)
      let u : Rˣ := (IsLocalRing.notMem_maximalIdeal.mp hnot_mem).unit
      have hxu : x = inc u := by
        apply Units.ext
        simpa [inc, u] using ha
      rw [hxu, hinc_map]
      ext
      · rfl
      · change IsLocalRing.residue R (1 + π * a) = 1
        simp [map_add, (IsLocalRing.residue_eq_zero_iff _).2 hpa_mem]
  refine ⟨h, hsurj, hp_map, hinc_map, hker, ?_⟩
  intro χ hle
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  obtain ⟨u₀, hu₀⟩ := hred_surj g
  let ζ : ℂˣ := χ (inc u₀)
  classical
  have hcard : Fintype.card kˣ = Fintype.card k - 1 := Fintype.card_units k
  have hq_pos : 0 < Fintype.card k - 1 := by
    rw [← hcard]
    exact Fintype.card_pos
  have hζ_pow : ζ ^ (Fintype.card k - 1) = 1 := by
    have hmem : inc u₀ ^ (Fintype.card k - 1) ∈ h.ker := by
      rw [MonoidHom.mem_ker, map_pow, hinc_map, hu₀, ← hcard]
      apply Prod.ext
      · simp
      · exact pow_card_eq_one
    have hχ := hle hmem
    rw [MonoidHom.mem_ker, map_pow] at hχ
    exact hχ
  have hrange : Set.range χ = Set.range (fun z : ℤ × ℤ => χ p ^ z.1 * ζ ^ z.2) := by
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, u, rfl⟩ := hdecomp x
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (red u))
      refine ⟨(n, m), ?_⟩
      have hmem : p ^ n * inc u * (p ^ n * inc u₀ ^ m)⁻¹ ∈ h.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hval_eq, map_mul, map_zpow, map_zpow,
            hp_map, hinc_map, hu₀]
        ext
        · simp [ofAdd_zsmul]
        · simp [hm]
      have hχ := hle hmem
      rw [MonoidHom.mem_ker, map_mul, map_inv] at hχ
      have hχ' : χ (p ^ n * inc u) = χ (p ^ n * inc u₀ ^ m) := eq_of_mul_inv_eq_one hχ
      simpa [ζ, map_mul, map_zpow] using hχ'.symm
    · rintro ⟨⟨n, m⟩, rfl⟩
      refine ⟨p ^ n * inc u₀ ^ m, ?_⟩
      simp [ζ]
  refine ⟨ζ, hζ_pow, hrange, ?_⟩
  intro F
  let L : IntermediateField F ℂ := IntermediateField.adjoin F ({ζ.val} : Set ℂ)
  let P : Polynomial F := Polynomial.X ^ (Fintype.card k - 1) - 1
  have hP_monic : P.Monic := by
    simpa [P] using Polynomial.monic_X_pow_sub_C (1 : F) hq_pos.ne'
  have hP_root : Polynomial.aeval ζ.val P = 0 := by
    have : ζ.val ^ (Fintype.card k - 1) = 1 := by
      simpa using congrArg Units.val hζ_pow
    simp [P, this]
  have hint : IsIntegral F ζ.val := ⟨P, hP_monic, hP_root⟩
  have hfin : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional hint
  have hrank : Module.finrank F L ≤ Fintype.card k - 1 := by
    rw [IntermediateField.adjoin.finrank hint]
    have hdvd : minpoly F ζ.val ∣ P := minpoly.dvd F ζ.val hP_root
    have hdeg_le : (minpoly F ζ.val).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
    have hP_deg : P.natDegree = Fintype.card k - 1 := by
      simpa [P] using Polynomial.natDegree_X_pow_sub_C (n := Fintype.card k - 1) (a := (1 : F))
    omega
  refine ⟨L, hfin, hrank, ?_⟩
  intro x
  have hxmem : χ x ∈ Set.range (fun z : ℤ × ℤ => χ p ^ z.1 * ζ ^ z.2) := by
    rw [← hrange]
    exact ⟨x, rfl⟩
  obtain ⟨⟨n, m⟩, hnm⟩ := hxmem
  have hval : (χ x).val = (χ p).val ^ n * ζ.val ^ m := by
    have := congrArg Units.val hnm
    simpa using this.symm
  rw [hval]
  have hp_in_F : (χ p).val ∈ F :=
    IntermediateField.subset_adjoin ℚ ({(χ p).val} : Set ℂ) (Set.mem_singleton _)
  have hp_in_L : (χ p).val ∈ L := L.algebraMap_mem ⟨(χ p).val, hp_in_F⟩
  have hζ_in_L : ζ.val ∈ L :=
    IntermediateField.subset_adjoin F ({ζ.val} : Set ℂ) (Set.mem_singleton _)
  exact L.mul_mem (zpow_mem hp_in_L n) (zpow_mem hζ_in_L m)
