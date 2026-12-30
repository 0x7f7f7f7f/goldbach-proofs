import Mathlib

theorem Conjectures.LanglandsBridges.V29Part4SplitDescentIsotypy : (by
  classical
  exact
    ∀ (G V D I : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup D] [Module ℂ D] (ρ : Representation ℂ G V)
      (σ : Representation ℂ G D) (K : Subgroup G) (T : I → V →ₗ[ℂ] D),
      (∀ U : Submodule ℂ V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤) →
      (∀ i g v, T i (ρ g v) = σ g (T i v)) →
      (⨆ i, (T i).range) = ⊤ →
      ∃ J : Set I, (⨆ i : J, (T i.val).range) = ⊤ ∧
        iSupIndep (fun i : J => (T i.val).range) ∧
        (∀ i : J, Function.Injective (T i.val)) ∧
        ∀ (m : ℕ) (x : Fin m → G) (eig : ℂ),
          (∀ v, (∀ k ∈ K, ρ k v = v) → ∑ j, ρ (x j) v = eig • v) →
          ∀ d, (∀ k ∈ K, σ k d = d) → ∑ j, σ (x j) d = eig • d) := by
  classical
  intro G V D I _ _ _ _ _ ρ σ K T hirr hT htop
  let Φ : (I →₀ V) →ₗ[ℂ] D := Finsupp.lsum ℂ T
  have hΦ1 : ∀ i v, Φ (Finsupp.single i v) = T i v := fun i v => Finsupp.lsum_single ℂ T i v
  have hΦ : ∀ f, Φ f = ∑ i ∈ f.support, T i (f i) := fun _ => rfl
  have hΦg : ∀ g f, Φ (Finsupp.mapRange.linearMap (ρ g) f) = σ g (Φ f) := by
    intro g f
    have : Φ ∘ₗ Finsupp.mapRange.linearMap (ρ g) = (σ g) ∘ₗ Φ := by
      refine Finsupp.lhom_ext fun i v => ?_
      change Φ (Finsupp.mapRange.linearMap (ρ g) (Finsupp.single i v)) = σ g (Φ (Finsupp.single i v))
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hΦ1, hΦ1, hT]
    exact LinearMap.congr_fun this f
  -- independent families
  obtain ⟨J, hJ⟩ := zorn_subset
    {J : Set I | ∀ f : I →₀ V, (f.support : Set I) ⊆ J → Φ f = 0 → f = 0} (by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with h0 | h0
    · refine ⟨∅, ?_, by rw [h0]; intro s hs; exact hs.elim⟩
      intro f hf _
      exact Finsupp.support_eq_empty.mp (Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hf))
    · refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      intro f hf h1
      obtain ⟨t, ht, hft⟩ := hch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion h0
        f.support.finite_toSet hf
      exact hc ht f hft h1)
  have hP : ∀ f : I →₀ V, (f.support : Set I) ⊆ J → Φ f = 0 → f = 0 := hJ.prop
  let M : Submodule ℂ D := ⨆ i : J, (T i.val).range
  have hMi : ∀ i ∈ J, ∀ v, T i v ∈ M := fun i hi v =>
    (le_iSup (fun i : J => (T i.val).range) ⟨i, hi⟩) ⟨v, rfl⟩
  have hMσ : ∀ g, ∀ d ∈ M, σ g d ∈ M := by
    intro g
    have : M ≤ M.comap (σ g) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨v, rfl⟩
      change σ g (T i.val v) ∈ M
      rw [← hT]; exact hMi _ i.2 _
    exact fun d hd => this hd
  have hall : ∀ i, (T i).range ≤ M := by
    intro i
    rcases hirr (M.comap (T i)) (fun g v hv => by
      change T i (ρ g v) ∈ M
      rw [hT]; exact hMσ g _ hv) with h | h
    · have hins : insert i J ∈
          {J : Set I | ∀ f : I →₀ V, (f.support : Set I) ⊆ J → Φ f = 0 → f = 0} := by
        intro f hf h0
        have hfi : f i = 0 := by
          by_cases hiJ : i ∈ J
          · have := hP f (by rwa [Set.insert_eq_of_mem hiJ] at hf) h0
            rw [this]; rfl
          have h1 : f i ∈ M.comap (T i) := by
            change T i (f i) ∈ M
            by_cases hi : i ∈ f.support
            · rw [hΦ, ← Finset.add_sum_erase _ _ hi] at h0
              rw [eq_neg_of_add_eq_zero_left h0]
              refine M.neg_mem (M.sum_mem fun j hj => hMi j ?_ _)
              exact (hf (Finset.mem_of_mem_erase hj)).resolve_left (Finset.ne_of_mem_erase hj)
            · rw [Finsupp.notMem_support_iff.mp hi, map_zero]; exact M.zero_mem
          rw [h] at h1
          exact (Submodule.mem_bot ℂ).mp h1
        refine hP f (fun j hj => (hf hj).resolve_left ?_) h0
        rintro rfl
        exact Finsupp.mem_support_iff.mp hj hfi
      have hi : i ∈ J := hJ.le_of_ge hins (Set.subset_insert i J) (Set.mem_insert i J)
      rintro _ ⟨v, rfl⟩
      exact hMi i hi v
    · rintro _ ⟨v, rfl⟩
      have : v ∈ M.comap (T i) := by rw [h]; trivial
      exact this
  have hMtop : M = ⊤ := top_le_iff.mp (htop ▸ iSup_le hall)
  have hsup : ∀ (A : Set I), ∀ i ∈ A, (T i).range ≤ (Finsupp.supported V ℂ A).map Φ := by
    rintro A i hi _ ⟨v, rfl⟩
    exact ⟨Finsupp.single i v, Finsupp.single_mem_supported ℂ v hi, hΦ1 i v⟩
  refine ⟨J, hMtop, ?_, ?_, ?_⟩
  · intro i
    rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ h2
    have h3 : (⨆ (j : J) (_ : j ≠ i), (T j.val).range) ≤
        (Finsupp.supported V ℂ (J \ {i.val})).map Φ :=
      iSup_le fun j => iSup_le fun hj => hsup _ _ ⟨j.2, fun h => hj (Subtype.ext h)⟩
    obtain ⟨f, hf, hfv⟩ := h3 h2
    have hf' : (f.support : Set I) ⊆ J \ {i.val} := (Finsupp.mem_supported ℂ f).mp hf
    have hfi : f i.val = 0 := by
      by_contra h
      exact (hf' (Finsupp.mem_support_iff.mpr h)).2 rfl
    have h4 : f - Finsupp.single i.val v = 0 := by
      refine hP _ (fun j hj => ?_) (by rw [map_sub, hfv, hΦ1, sub_self])
      by_contra hjJ
      have h5 : f j = 0 := by
        by_contra h
        exact hjJ (hf' (Finsupp.mem_support_iff.mpr h)).1
      have h6 : i.val ≠ j := fun h => hjJ (h ▸ i.2)
      exact Finsupp.mem_support_iff.mp hj (by
        rw [Finsupp.sub_apply, h5, Finsupp.single_eq_of_ne' h6, sub_zero])
    have h7 : v = 0 := by
      have := DFunLike.congr_fun h4 i.val
      rw [Finsupp.sub_apply, hfi, Finsupp.single_eq_same, zero_sub] at this
      exact neg_eq_zero.mp this
    change T i.val v = 0
    rw [h7, map_zero]
  · intro i
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact Finsupp.single_eq_zero.mp (hP (Finsupp.single i.val v)
      (fun j hj => by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]; exact i.2)
      (by rw [hΦ1, hv]))
  · intro m x eig heig d hd
    have h1 : M ≤ (Finsupp.supported V ℂ J).map Φ := iSup_le fun i => hsup J i.val i.2
    have h2 : d ∈ M := by rw [hMtop]; trivial
    obtain ⟨f, hf, rfl⟩ := h1 h2
    have hf' : (f.support : Set I) ⊆ J := (Finsupp.mem_supported ℂ f).mp hf
    have hfix : ∀ i, ∀ k ∈ K, ρ k (f i) = f i := by
      intro i k hk
      have h3 : Finsupp.mapRange.linearMap (ρ k) f - f = 0 := by
        refine hP _ (fun j hj => ?_) (by rw [map_sub, hΦg, hd k hk, sub_self])
        by_contra hjJ
        have h5 : f j = 0 := by
          by_contra h
          exact hjJ (hf' (Finsupp.mem_support_iff.mpr h))
        exact Finsupp.mem_support_iff.mp hj (by
          rw [Finsupp.sub_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, h5,
            map_zero, sub_zero])
      have := DFunLike.congr_fun h3 i
      rw [Finsupp.sub_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
      exact sub_eq_zero.mp this
    simp only [hΦ, map_sum, ← hT]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum, heig _ (hfix i), map_smul]
