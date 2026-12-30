import Mathlib

theorem Conjectures.LanglandsBridges.V215Part9CechHomologySupport : (by
  classical
  exact
    ∀ (R A B C : Type) [CommRing R]
      [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      (u : A →ₗ[R] B) (v : B →ₗ[R] C) (s : Finset R),
      v.comp u = 0 →
      ((∀ t : Finset R, t ⊆ s → t.Nonempty →
        let S := Submonoid.powers (∏ z ∈ t, z)
        LinearMap.range (LocalizedModule.map S u) = LinearMap.ker (LocalizedModule.map S v)) ↔
       (∀ b : B, v b = 0 → ∃ n : ℕ, ∀ a ∈ (Ideal.span (↑s : Set R)) ^ n,
         a • b ∈ LinearMap.range u))) := by
  classical
  intro R A B C _ _ _ _ _ _ _ u v s hvu
  have hmap : ∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (S : Submonoid R) (f : M →ₗ[R] N) (m : M) (c : S),
      LocalizedModule.map S f (LocalizedModule.mk m c) = LocalizedModule.mk (f m) c := by
    intro M N _ _ _ _ S f m c
    rw [LocalizedModule.map_mk]
  have hvu' : ∀ a, v (u a) = 0 := fun a => LinearMap.congr_fun hvu a
  constructor
  · intro h b hb
    let I : Ideal R := (LinearMap.range u).comap (LinearMap.toSpanSingleton R B b)
    have hI : ∀ r, r ∈ I ↔ r • b ∈ LinearMap.range u := fun r => Iff.rfl
    have hrad : Ideal.span (↑s : Set R) ≤ I.radical := by
      refine Ideal.span_le.2 fun z hz => ?_
      have h1 := h {z} (Finset.singleton_subset_iff.2 hz) (Finset.singleton_nonempty z)
      dsimp only at h1
      have h2 : LocalizedModule.mk b (1 : Submonoid.powers (∏ z ∈ {z}, z)) ∈ LinearMap.ker (LocalizedModule.map (Submonoid.powers (∏ z ∈ {z}, z)) v) := by
        rw [LinearMap.mem_ker, hmap, hb, LocalizedModule.zero_mk]
      rw [← h1] at h2
      obtain ⟨y, hy⟩ := h2
      induction y using LocalizedModule.induction_on with
      | h a c =>
        rw [hmap, LocalizedModule.mk_eq] at hy
        obtain ⟨d, hd⟩ := hy
        obtain ⟨n, hn⟩ := (d * c).2
        refine ⟨n, (hI _).2 ⟨d.val • a, ?_⟩⟩
        have h3 : z ^ n = (d * c).val := by
          rw [← hn]
          change z ^ n = (∏ z ∈ {z}, z) ^ n
          rw [Finset.prod_singleton]
        rw [h3, map_smul]
        have h4 : d.val • u a = d.val • (c.val • b) := by
          have h5 : d.val • ((1 : R) • u a) = d.val • (c.val • b) := hd
          rwa [one_smul] at h5
        rw [h4, smul_smul]
        rfl
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad ⟨s, rfl⟩
    exact ⟨n, fun a ha => (hI a).1 (hn ha)⟩
  · intro h t hts ht S
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      induction y using LocalizedModule.induction_on with
      | h a c => rw [LinearMap.mem_ker, hmap, hmap, hvu', LocalizedModule.zero_mk]
    · intro x hx
      induction x using LocalizedModule.induction_on with
      | h b c =>
        rw [LinearMap.mem_ker, hmap, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hx
        obtain ⟨d, hd⟩ := hx
        have hd' : v (d.val • b) = 0 := by
          have h5 : d.val • ((1 : R) • v b) = d.val • (c.val • (0 : C)) := hd
          rw [one_smul, smul_zero, smul_zero] at h5
          rw [map_smul, h5]
        obtain ⟨n, hn⟩ := h _ hd'
        have hf : (∏ z ∈ t, z) ∈ Ideal.span (↑s : Set R) := by
          obtain ⟨z, hz⟩ := ht
          rw [← Finset.mul_prod_erase _ _ hz]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (hts hz))
        obtain ⟨a, ha⟩ := hn _ (Ideal.pow_mem_pow hf n)
        let g : S := ⟨(∏ z ∈ t, z) ^ n, n, rfl⟩
        refine ⟨LocalizedModule.mk a (c * g * d), ?_⟩
        rw [hmap, ha, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        change (1 : R) • (c.val • ((∏ z ∈ t, z) ^ n • (d.val • b))) = (1 : R) • ((c.val * (∏ z ∈ t, z) ^ n * d.val) • b)
        simp only [smul_smul, one_mul, mul_assoc]
