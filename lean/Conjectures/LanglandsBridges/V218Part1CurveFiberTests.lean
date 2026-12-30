import Mathlib

theorem Conjectures.LanglandsBridges.V218Part1CurveFiberTests : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDedekindDomain R]
      (A : Type) [Ring A] [Algebra R A]
      (M : Type) [AddCommGroup M] [Module R M] [Module A M]
      [IsScalarTower R A M] [Module.Finite A M] (f : R),
      {I : Ideal R | I.IsMaximal}.Infinite → f ≠ 0 →
      Module.Projective (Localization.Away f)
        (LocalizedModule (Submonoid.powers f) M) →
      ((∀ I : Ideal R, I.IsMaximal → I • (⊤ : Submodule R M) = ⊤) → Subsingleton M) ∧
      (Module.Flat R M → ∀ v : M,
        {I : Ideal R | I.IsMaximal ∧ v ∈ I • (⊤ : Submodule R M)}.Infinite → v = 0)) := by
  classical
  intro R _ _ A _ _ M _ _ _ _ _ f hinf hf hproj
  have fin : ∀ a : R, a ≠ 0 → {I : Ideal R | I.IsMaximal ∧ a ∈ I}.Finite := by
    intro a ha
    have h0 : Ideal.span {a} ≠ 0 := fun h => ha (Ideal.span_singleton_eq_bot.1 h)
    refine ((Ideal.finite_factors h0).image (fun v => v.asIdeal)).subset ?_
    rintro I ⟨hI, haI⟩
    exact ⟨⟨I, hI.isPrime, fun h => ha (by rw [h] at haI; exact haI)⟩,
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 haI), rfl⟩
  let g := LocalizedModule.mkLinearMap (Submonoid.powers f) M
  have core : ∀ v : M, {I : Ideal R | I.IsMaximal ∧ v ∈ I • (⊤ : Submodule R M)}.Infinite → g v = 0 := by
    intro v hv
    rw [← Module.forall_dual_apply_eq_zero_iff (Localization.Away f)]
    intro φ
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Submonoid.powers f) (φ (g v))
    dsimp only at has
    have ha : a = 0 := by
      by_contra ha
      obtain ⟨I, ⟨hI, hvI⟩, hnI⟩ := (hv.diff (fin (a * f) (mul_ne_zero ha hf))).nonempty
      have := hI.isPrime
      have hfI : f ∉ I := fun h => hnI ⟨hI, I.mul_mem_left a h⟩
      have hm : ∀ m ∈ I • (⊤ : Submodule R M), φ (g m) ∈ I.map (algebraMap R (Localization.Away f)) := by
        intro m hm
        refine Submodule.smul_induction_on hm ?_ ?_
        · intro r hr n _
          rw [map_smul, ← algebraMap_smul (Localization.Away f) r (g n), map_smul, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
        · intro x y hx hy
          rw [map_add, map_add]
          exact Ideal.add_mem _ hx hy
      have h1 : algebraMap R (Localization.Away f) a ∈ I.map (algebraMap R (Localization.Away f)) := by
        rw [← has]
        exact Ideal.mul_mem_right _ _ (hm v hvI)
      have h2 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f) (I := I) this
        ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).2 hfI)
      have h3 : a ∈ I := by
        rw [← h2]
        exact h1
      exact hnI ⟨hI, I.mul_mem_right f h3⟩
    rw [ha, map_zero] at has
    exact (IsLocalization.map_units (Localization.Away f) s).mul_left_eq_zero.1 has
  have tor : ∀ v : M, g v = 0 → ∃ n : ℕ, f ^ n • v = 0 := by
    intro v hv
    obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) g).1 hv
    exact ⟨n, h⟩
  constructor
  · intro h
    have hall : ∀ v : M, ∃ n : ℕ, f ^ n • v = 0 := by
      intro v
      refine tor v (core v (hinf.mono ?_))
      intro I hI
      exact ⟨hI, by rw [h I hI]; exact Submodule.mem_top⟩
    choose n hn using hall
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule A M).FG)
    have hN : ∀ v : M, f ^ (∑ x ∈ s, n x) • v = 0 := by
      intro v
      have hv : v ∈ Submodule.span A (s : Set M) := by rw [hs]; exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc⟩ := pow_dvd_pow f (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hx)
        rw [hc, mul_comm, mul_smul, hn, smul_zero]
      | zero => rw [smul_zero]
      | add x y _ _ hx hy => rw [smul_add, hx, hy, zero_add]
      | smul a x _ hx => rw [smul_comm, hx, smul_zero]
    have hJ : ∀ J : Ideal R, J ≠ 0 → J • (⊤ : Submodule R M) = ⊤ := by
      intro J
      refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
      · exact fun h => absurd rfl h
      · intro I hI _
        rw [Ideal.isUnit_iff.1 hI, Submodule.top_smul]
      · intro I P _ hP ih hne
        have hPm : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
        rw [Submodule.mul_smul, ih (right_ne_zero_of_mul hne), h P hPm]
    have ht := hJ (Ideal.span {f ^ (∑ x ∈ s, n x)}) (fun e => pow_ne_zero _ hf (Ideal.span_singleton_eq_bot.1 e))
    refine subsingleton_of_forall_eq 0 fun v => ?_
    have hv : v ∈ Ideal.span {f ^ (∑ x ∈ s, n x)} • (⊤ : Submodule R M) := by rw [ht]; exact Submodule.mem_top
    rw [Submodule.ideal_span_singleton_smul] at hv
    obtain ⟨w, _, hw⟩ := hv
    rw [← hw]
    exact hN w
  · intro hflat v hv
    obtain ⟨n, hn⟩ := tor v (core v hv)
    exact (smul_eq_zero_iff_right (pow_ne_zero n hf)).1 hn
