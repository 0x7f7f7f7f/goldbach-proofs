import Mathlib

theorem Conjectures.LanglandsBridges.V27Part5QuadraticIdeleExtension : (by
  classical
  exact
    ∀ (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      (H : Subgroup A) (d : A →* Multiplicative ℤ) (σ : A ≃* A) (ε : H →* ℂˣ),
      IsCompact (d.ker : Set A) →
      (∀ S : Set A, IsOpen S → (1 : A) ∈ S →
        ∃ J : Subgroup A, IsOpen (J : Set A) ∧ J ≤ d.ker ∧ (J : Set A) ⊆ S) →
      (∃ h : H, d h.val ≠ 1) → IsOpen (ε.ker : Set H) →
      (∀ h, ε h ^ 2 = 1) →
      (∀ x, ∃ y : H, y.val = x * σ x ∧ ε y = 1) →
      ∃ Υ : A →* ℂˣ, Continuous Υ ∧ IsOpen (Υ.ker : Set A) ∧
        (Set.range Υ).Finite ∧ (∀ h : H, Υ h.val = ε h) ∧
        ∀ x, Υ (σ x) = (Υ x)⁻¹) := by
  classical
  intro A _ _ _ H d σ ε hc hbase hd hε hq hx
  obtain ⟨S, hSo, hS⟩ := isOpen_induced_iff.mp hε
  have hSm : ∀ h : H, h.val ∈ S → ε h = 1 := fun h hh => by
    have : h ∈ (Subtype.val ⁻¹' S : Set H) := hh
    rw [hS] at this
    exact this
  have h1S : (1 : A) ∈ S := by
    have : (1 : H) ∈ (Subtype.val ⁻¹' S : Set H) := by rw [hS]; exact map_one ε
    exact this
  obtain ⟨J, hJo, hJd, hJS⟩ := hbase S hSo h1S
  let N : Subgroup A := J ⊔ ε.ker.map H.subtype
  have hNk : ∀ h : H, ε h = 1 → h.val ∈ N := fun h hh =>
    (le_sup_right : ε.ker.map H.subtype ≤ N) (Subgroup.mem_map_of_mem H.subtype (MonoidHom.mem_ker.mpr hh))
  have hNH : ∀ h : H, h.val ∈ N → ε h = 1 := by
    intro h hh
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hh
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hz
    have h2 : (h * k⁻¹).val = y := by
      change h.val * k.val⁻¹ = y
      rw [← hyz]; exact mul_inv_cancel_right y k.val
    have h3 := hSm (h * k⁻¹) (by rw [h2]; exact hJS hy)
    rwa [map_mul, map_inv, MonoidHom.mem_ker.mp hk, inv_one, mul_one] at h3
  have hJK : J.relIndex d.ker ≠ 0 := by
    have : CompactSpace d.ker := isCompact_iff_compactSpace.mp hc
    have h2 : IsOpen ((J.subgroupOf d.ker : Subgroup d.ker) : Set d.ker) := hJo.preimage continuous_subtype_val
    have : Finite (d.ker ⧸ J.subgroupOf d.ker) := Subgroup.quotient_finite_of_isOpen _ h2
    exact Subgroup.index_ne_zero_of_finite
  have hNK : N.relIndex d.ker ≠ 0 := fun h => hJK (Subgroup.relIndex_eq_zero_of_le_left le_sup_left h)
  have hNi : N.index ≠ 0 := by
    obtain ⟨h, hh⟩ := hd
    have h2 : d (h * h).val ≠ 1 := by
      change d (h.val * h.val) ≠ 1
      rw [map_mul]
      intro h3
      apply hh
      have h4 : (d h.val).toAdd + (d h.val).toAdd = 0 := h3
      have h5 : (d h.val).toAdd = 0 := by omega
      exact h5
    have h3 : (h * h).val ∈ N := hNk _ (by rw [map_mul, ← pow_two, hq])
    have h4 : (N.map d).index ≠ 0 := by
      have h5 : (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (d (h * h).val).toAdd)) ≤ N.map d := by
        intro y hy
        obtain ⟨m, hm⟩ := hy
        have h6 : (d (h * h).val) ^ m = y := hm
        rw [← h6]
        exact Subgroup.zpow_mem _ (Subgroup.mem_map_of_mem d h3) m
      intro h7
      have h8 := Subgroup.index_dvd_of_le h5
      rw [h7, zero_dvd_iff, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_eq_zero] at h8
      exact h2 h8
    have h5 : ((N.map d).comap d).index ≠ 0 := by
      rw [Subgroup.index_comap]
      intro h6
      exact h4 (Subgroup.index_eq_zero_of_relIndex_eq_zero h6)
    rw [Subgroup.comap_map_eq] at h5
    rw [← Subgroup.relIndex_mul_index (le_sup_left : N ≤ N ⊔ d.ker), Subgroup.relIndex_sup_left]
    exact mul_ne_zero hNK h5
  have hfi : N.FiniteIndex := ⟨hNi⟩
  let π : A →* A ⧸ N := QuotientGroup.mk' N
  have hπ : ∀ a, π a = 1 ↔ a ∈ N := fun a => QuotientGroup.eq_one_iff a
  have hφ : Function.Surjective (π.subgroupMap H) := MonoidHom.subgroupMap_surjective π H
  have hker : (π.subgroupMap H).ker ≤ ε.ker := fun h hh =>
    MonoidHom.mem_ker.mpr (hNH h ((hπ _).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hh))))
  let εb : H.map π →* ℂˣ := (π.subgroupMap H).liftOfSurjective hφ ⟨ε, hker⟩
  have hεb : ∀ h, εb (π.subgroupMap H h) = ε h := fun h =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have : NeZero (Monoid.exponent (A ⧸ N)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := MonoidHom.domRestrict_surjective ℂ (H.map π) εb
  have hNo : IsOpen (N : Set A) := Subgroup.isOpen_mono (le_sup_left : J ≤ N) hJo
  have hNker : N ≤ (χ.comp π).ker := fun a ha => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, (hπ a).mpr ha, map_one]
  have hko : IsOpen ((χ.comp π).ker : Set A) := Subgroup.isOpen_mono hNker hNo
  refine ⟨χ.comp π, ?_, hko, ?_, fun h => ?_, fun x => ?_⟩
  · refine continuous_of_continuousAt_one _ ?_
    intro U hU
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (hko.mem_nhds (Subgroup.one_mem _)) fun a ha => ?_
    have h2 : (χ.comp π) a = 1 := ha
    change (χ.comp π) a ∈ U
    rw [h2]
    have := mem_of_mem_nhds hU
    rwa [map_one] at this
  · refine (Set.finite_range χ).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨π a, rfl⟩
  · rw [← hεb h, ← hχ]; rfl
  · obtain ⟨y, hy1, hy2⟩ := hx x
    have h2 := hNker (hNk y hy2)
    rw [hy1, MonoidHom.mem_ker, map_mul] at h2
    exact eq_inv_of_mul_eq_one_right h2
