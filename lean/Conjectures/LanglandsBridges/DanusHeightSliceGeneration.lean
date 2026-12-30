import Mathlib

theorem Conjectures.LanglandsBridges.DanusHeightSliceGeneration : (by
  classical
  exact
    ∀ (A X H : Type) [Group A] [MulAction A X] [AddCommGroup H]
      (d : A →* Multiplicative H) (ht : X → H) (χ : A →* ℂˣ)
      (B : Finset X) (D : Finset H) (U : Submodule ℂ (X → ℂ)),
      let T := fun (a : A) (v : X → ℂ) (x : X) => (χ a).val * v (a⁻¹ • x)
      let cut := fun (h : H) (v : X → ℂ) (x : X) => if ht x = h then v x else 0
      Function.Injective d →
      (∀ a x, ht (a • x) = (d a).toAdd + ht x) →
      (∀ h : H, ∃ a, (d a).toAdd + h ∈ D) →
      (∀ v ∈ U, (Function.support v).Finite) →
      (∀ v ∈ U, ∀ x, v x ≠ 0 → ∃ a : A, ∃ y ∈ B, a • y = x) →
      (∀ h v, v ∈ U → cut h v ∈ U) →
      (∀ a v, v ∈ U → T a v ∈ U) →
      ∃ F : Finset (X → ℂ), F.card ≤ B.card * D.card ∧
        (∀ v ∈ F, v ∈ U ∧ ∀ x, v x ≠ 0 → ht x ∈ D) ∧
        Submodule.span ℂ {w | ∃ a, ∃ v ∈ F, T a v = w} = U) := by
  classical
  intro A X H _ _ _ d ht χ B D U T cut hd hht hD_cov hfin hB hcut hT
  let mask : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun v x => if ht x ∈ D then 0 else v x
      map_add' := fun v w => by funext x; by_cases hx : ht x ∈ D <;> simp [hx]
      map_smul' := fun c v => by funext x; by_cases hx : ht x ∈ D <;> simp [hx] }
  let UD : Submodule ℂ (X → ℂ) := U ⊓ LinearMap.ker mask
  have mem_UD_iff : ∀ v, v ∈ UD ↔ v ∈ U ∧ ∀ x, v x ≠ 0 → ht x ∈ D := by
    intro v
    constructor
    · rintro ⟨hvU, hvK⟩
      refine ⟨hvU, fun x hx => ?_⟩
      by_contra hnot
      have h0 := congrFun (LinearMap.mem_ker.mp hvK) x
      simp [mask, hnot] at h0
      exact hx h0
    · rintro ⟨hvU, hvD⟩
      refine ⟨hvU, LinearMap.mem_ker.mpr ?_⟩
      funext x
      by_cases hx : ht x ∈ D
      · simp [mask, hx]
      · simp only [mask, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hx, Pi.zero_apply]
        by_contra hne
        exact hx (hvD x hne)
  let Sfin : Finset X := (B ×ˢ D).biUnion fun p =>
    if h : ∃ a : A, (d a).toAdd + ht p.1 = p.2 then {h.choose • p.1} else ∅
  have hSfin_card : Sfin.card ≤ B.card * D.card := by
    calc Sfin.card
        ≤ ∑ p ∈ B ×ˢ D,
            (if h : ∃ a : A, (d a).toAdd + ht p.1 = p.2 then ({h.choose • p.1} : Finset X) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ B ×ˢ D, 1 := by
          apply Finset.sum_le_sum
          intro p _
          split_ifs <;> simp
      _ = (B ×ˢ D).card := by simp
      _ = B.card * D.card := Finset.card_product B D
  have hSfin_mem : ∀ v ∈ UD, ∀ x, v x ≠ 0 → x ∈ Sfin := by
    intro v hv x hx
    have ⟨hvU, hvD⟩ := (mem_UD_iff v).mp hv
    obtain ⟨a, y, hyB, rfl⟩ := hB v hvU x hx
    have hD : ht (a • y) ∈ D := hvD (a • y) hx
    have hex : ∃ a' : A, (d a').toAdd + ht y = ht (a • y) := ⟨a, (hht a y).symm⟩
    refine Finset.mem_biUnion.mpr ⟨(y, ht (a • y)), Finset.mem_product.mpr ⟨hyB, hD⟩, ?_⟩
    simp only [dite_eq_left hex, Finset.mem_singleton]
    have hchoose : hex.choose = a := by
      apply hd
      have h1 : (d hex.choose).toAdd = (d a).toAdd := by
        simpa using congrArg (fun z => z - ht y) (hex.choose_spec.trans (hht a y))
      simpa using congrArg Multiplicative.ofAdd h1
    rw [hchoose]
  let res : UD →ₗ[ℂ] (Sfin → ℂ) :=
    { toFun := fun v x => v.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    intro u v huv
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ Sfin
    · exact congrFun huv ⟨x, hx⟩
    · have hu0 : u.val x = 0 := by
        by_contra hne
        exact hx (hSfin_mem u.val u.property x hne)
      have hv0 : v.val x = 0 := by
        by_contra hne
        exact hx (hSfin_mem v.val v.property x hne)
      rw [hu0, hv0]
  have : FiniteDimensional ℂ UD := Module.Finite.of_injective res hres_inj
  have hfinrank : Module.finrank ℂ UD ≤ B.card * D.card := by
    calc Module.finrank ℂ UD
        ≤ Module.finrank ℂ (Sfin → ℂ) := LinearMap.finrank_le_finrank_of_injective hres_inj
      _ = Sfin.card := by simp
      _ ≤ B.card * D.card := hSfin_card
  let b := Module.finBasis ℂ UD
  let F : Finset (X → ℂ) := Finset.univ.image (fun i => (b i).val)
  have hF_card : F.card ≤ B.card * D.card := by
    calc F.card
        ≤ (Finset.univ : Finset (Fin (Module.finrank ℂ UD))).card := Finset.card_image_le
      _ = Module.finrank ℂ UD := by simp
      _ ≤ B.card * D.card := hfinrank
  have hF_sub : ∀ v ∈ F, v ∈ U ∧ ∀ x, v x ≠ 0 → ht x ∈ D := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_UD_iff (b i).val).mp (b i).property
  refine ⟨F, hF_card, hF_sub, ?_⟩
  let W : Submodule ℂ (X → ℂ) := Submodule.span ℂ {w | ∃ a, ∃ v ∈ F, T a v = w}
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro w ⟨a, v, hvF, rfl⟩
    exact hT a v (hF_sub v hvF).1
  · intro v hvU
    let Hfin : Finset H := (hfin v hvU).toFinset.image ht
    have hv_sum : v = ∑ h ∈ Hfin, cut h v := by
      funext x
      rw [Finset.sum_apply]
      by_cases hx : v x = 0
      · symm
        rw [hx]
        apply Finset.sum_eq_zero
        intro h _
        simp [cut, hx]
      · have hmem : ht x ∈ Hfin :=
          Finset.mem_image.mpr ⟨x, (hfin v hvU).mem_toFinset.mpr hx, rfl⟩
        rw [Finset.sum_eq_single (ht x)]
        · simp [cut]
        · intro h _ hne
          simp [cut, Ne.symm hne]
        · intro hnot
          exact (hnot hmem).elim
    rw [hv_sum]
    apply W.sum_mem
    intro h _
    obtain ⟨a, haD⟩ := hD_cov h
    have hT_mem : T a (cut h v) ∈ UD := by
      rw [mem_UD_iff]
      refine ⟨hT a (cut h v) (hcut h v hvU), fun x hx => ?_⟩
      have hcut_ne : cut h v (a⁻¹ • x) ≠ 0 := by
        intro h0
        apply hx
        simp [T, h0]
      have hht_eq : ht (a⁻¹ • x) = h := by
        by_contra hne
        exact hcut_ne (by simp [cut, hne])
      have htx : ht x = (d a).toAdd + h := by
        have := hht a (a⁻¹ • x)
        rw [smul_inv_smul, hht_eq] at this
        exact this
      rw [htx]
      exact haD
    let Ta : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
      { toFun := T a⁻¹
        map_add' := fun u w => by funext x; simp [T, mul_add]
        map_smul' := fun c u => by funext x; simp [T]; ring }
    have hinv : Ta (T a (cut h v)) = cut h v := by
      funext x
      simp only [Ta, LinearMap.coe_mk, AddHom.coe_mk, T, inv_inv, inv_smul_smul]
      have hχ : (χ a⁻¹).val * (χ a).val = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      rw [← mul_assoc, hχ, one_mul]
    have hrepr : ∑ i, (b.repr ⟨T a (cut h v), hT_mem⟩ i) • (b i).val = T a (cut h v) := by
      have hsr := congrArg Subtype.val (b.sum_repr ⟨T a (cut h v), hT_mem⟩)
      rwa [Submodule.coe_sum] at hsr
    rw [← hinv, ← hrepr, map_sum]
    apply W.sum_mem
    intro i _
    rw [map_smul]
    apply W.smul_mem
    exact Submodule.subset_span ⟨a⁻¹, (b i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
