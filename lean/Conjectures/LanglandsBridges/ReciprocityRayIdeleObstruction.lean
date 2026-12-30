import Mathlib

theorem Conjectures.LanglandsBridges.ReciprocityRayIdeleObstruction : (by
  classical
  exact
    ∀ (I : Type) (L : I → Type) [∀ i, CommGroup (L i)] [∀ i, TopologicalSpace (L i)]
      [∀ i, IsTopologicalGroup (L i)] (K J : ∀ i, Subgroup (L i))
      (v : ∀ i, L i →* Multiplicative ℤ) (U : Set I) (α : I → ℂˣ),
      let A := RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite
      ∀ P : Subgroup A,
      (Uᶜ).Finite → (∀ i, (v i).ker = K i) →
      (∀ i, IsOpen (K i : Set (L i)) ∧ IsOpen (J i : Set (L i))) →
      (∀ i ∈ U, J i = K i) →
      Iff (∀ x ∈ P, (∀ i ∉ U, x i ∈ J i) →
        (∏ᶠ i, if i ∈ U then α i ^ (v i (x i)).toAdd else 1) = 1)
        (∃ χ : A →* ℂˣ, IsLocallyConstant χ ∧
          (∀ x ∈ P, χ x = 1) ∧
          (∀ x : A, (∀ i, x i ∈ J i) → χ x = 1) ∧
          ∀ i ∈ U, ∀ g, χ (RestrictedProduct.mulSingle K i g) = α i ^ (v i g).toAdd)) := by
  classical
  intro I L _ _ _ K J v U α A P hU hv ho hJK
  have ext : ∀ (M N : Type) [CommGroup M] [CommGroup N] (f : M →* N), Function.Injective f → ∀ g : M →* ℂˣ,
      ∃ h : N →* ℂˣ, ∀ m, h (f m) = g m := by
    intro M N _ _ f hf g
    letI r1 : RootableBy ℂˣ ℕ := rootableByOfPowLeftSurj _ _ fun {n} hn x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Nat.pos_of_ne_zero hn)
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hn] at hz
        exact x.ne_zero hz.symm
      exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)⟩
    letI r2 : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat _
    letI r3 : DivisibleBy (Additive ℂˣ) ℤ :=
      { div := fun a n => Additive.ofMul (RootableBy.root a.toMul n)
        div_zero := fun a => congrArg Additive.ofMul (RootableBy.root_zero a.toMul)
        div_cancel := fun a hn => congrArg Additive.ofMul (RootableBy.root_cancel a.toMul hn) }
    obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
      (MonoidHom.toAdditive f) hf (MonoidHom.toAdditive g)
    exact ⟨MonoidHom.toAdditive.symm h, fun m => DFunLike.congr_fun hh (Additive.ofMul m)⟩
  let t : A → I → ℂˣ := fun x i => if i ∈ U then α i ^ (v i (x i)).toAdd else 1
  have htK : ∀ (x : A) i, x i ∈ K i → t x i = 1 := by
    intro x i hi
    change (if i ∈ U then α i ^ (v i (x i)).toAdd else 1) = 1
    rw [← hv i, MonoidHom.mem_ker] at hi
    rw [hi, toAdd_one, zpow_zero, ite_self]
  have htf : ∀ x : A, (Function.mulSupport (t x)).Finite := by
    intro x
    have h1 : {i | ¬ x i ∈ K i}.Finite := x.2
    exact h1.subset fun i hi h => hi (htK x i h)
  have htm : ∀ (x y : A) i, t (x * y) i = t x i * t y i := by
    intro x y i
    change (if i ∈ U then α i ^ (v i (x i * y i)).toAdd else 1) =
      (if i ∈ U then α i ^ (v i (x i)).toAdd else 1) * (if i ∈ U then α i ^ (v i (y i)).toAdd else 1)
    split_ifs
    · rw [map_mul, toAdd_mul, zpow_add]
    · rw [one_mul]
  let θ : A →* ℂˣ :=
    { toFun := fun x => ∏ᶠ i, t x i
      map_one' := by
        rw [finprod_congr fun i => htK 1 i (one_mem _), finprod_one]
      map_mul' := fun x y => by
        rw [finprod_congr fun i => htm x y i]
        exact finprod_mul_distrib (htf x) (htf y) }
  let H : Subgroup A :=
    { carrier := {x | ∀ i ∉ U, x i ∈ J i}
      mul_mem' := fun ha hb i hi => mul_mem (ha i hi) (hb i hi)
      one_mem' := fun i _ => one_mem _
      inv_mem' := fun ha i hi => inv_mem (ha i hi) }
  constructor
  · intro hP
    let g : H ⧸ P.subgroupOf H →* ℂˣ := QuotientGroup.lift (P.subgroupOf H) (θ.comp H.subtype) (fun x hx => hP x.val hx x.2)
    let f : H ⧸ P.subgroupOf H →* A ⧸ P := QuotientGroup.map (P.subgroupOf H) P H.subtype le_rfl
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro a
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      intro hx
      exact (QuotientGroup.eq_one_iff x).mpr ((QuotientGroup.eq_one_iff (N := P) x.val).mp hx)
    obtain ⟨h, hh⟩ := ext _ _ f hf g
    let χ : A →* ℂˣ := h.comp (QuotientGroup.mk' P)
    have hχH : ∀ x ∈ H, χ x = θ x := fun x hx => hh (QuotientGroup.mk (⟨x, hx⟩ : H))
    have hχJ : ∀ x : A, (∀ i, x i ∈ J i) → χ x = 1 := by
      intro x hx
      rw [hχH x (fun i _ => hx i)]
      change ∏ᶠ i, t x i = 1
      have h1 : ∀ i, t x i = 1 := by
        intro i
        by_cases hi : i ∈ U
        · exact htK x i (hJK i hi ▸ hx i)
        · exact if_neg hi
      rw [finprod_congr h1, finprod_one]
    refine ⟨χ, ?_, ?_, hχJ, ?_⟩
    · haveI : Fact (∀ i, IsOpen (K i : Set (L i))) := ⟨fun i => (ho i).1⟩
      let Z : Set A := {x : A | ∀ i, x.1 i ∈ (K i : Set (L i))} ∩ ⋂ i ∈ Uᶜ, {x : A | x i ∈ J i}
      have hS : IsOpen Z :=
        (RestrictedProduct.isOpen_forall_mem fun i => (ho i).1).inter
          (hU.isOpen_biInter fun i _ => (ho i).2.preimage (RestrictedProduct.continuous_eval i))
      rw [IsLocallyConstant.iff_exists_open]
      intro x
      refine ⟨_, hS.preimage (show Continuous (fun y : A => x⁻¹ * y) from continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
      · change x⁻¹ * x ∈ Z
        rw [inv_mul_cancel]
        exact ⟨fun i => one_mem (K i), Set.mem_iInter₂.mpr fun i _ => one_mem (J i)⟩
      · have h1 : χ (x⁻¹ * y) = 1 := by
          apply hχJ
          intro i
          by_cases hi : i ∈ U
          · rw [hJK i hi]; exact hy.1 i
          · exact Set.mem_iInter₂.mp hy.2 i hi
        rw [map_mul, map_inv] at h1
        exact (inv_mul_eq_one.mp h1).symm
    · intro x hx
      change h (QuotientGroup.mk x) = 1
      rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]
    · intro i hi g
      have h1 : RestrictedProduct.mulSingle K i g ∈ H := by
        intro j hj
        have hne : j ≠ i := by rintro rfl; exact hj hi
        rw [RestrictedProduct.mulSingle_eq_of_ne K g hne]
        exact one_mem _
      rw [hχH _ h1]
      change ∏ᶠ j, t _ j = _
      rw [finprod_eq_single _ i]
      · change (if i ∈ U then α i ^ (v i (RestrictedProduct.mulSingle K i g i)).toAdd else 1) = _
        rw [if_pos hi, RestrictedProduct.mulSingle_eq_same]
      · intro j hj
        apply htK
        rw [RestrictedProduct.mulSingle_eq_of_ne K g hj]
        exact one_mem _
  · rintro ⟨χ, -, hχP, hχJ, hχs⟩ x hx hxJ
    have hfin : {i | ¬ x i ∈ K i}.Finite := x.2
    let F : Finset I := hfin.toFinset.filter fun i => i ∈ U
    have hF : ∀ i, i ∈ F ↔ x i ∉ K i ∧ i ∈ U := fun i => by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
    have hpr : ∀ (s : Finset I) j, (∏ i ∈ s, RestrictedProduct.mulSingle K i (x i) : A) j = if j ∈ s then x j else 1 := by
      intro s j
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, if_neg (Finset.notMem_empty j)]; rfl
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, RestrictedProduct.mul_apply, ih]
        by_cases hj : j = a
        · subst hj
          rw [if_neg ha, if_pos (Finset.mem_insert_self _ _), mul_one, RestrictedProduct.mulSingle_eq_same]
        · rw [RestrictedProduct.mulSingle_eq_of_ne K _ hj, one_mul]
          by_cases hs : j ∈ s
          · rw [if_pos hs, if_pos (Finset.mem_insert_of_mem hs)]
          · rw [if_neg hs, if_neg (fun h => (Finset.mem_insert.mp h).elim hj hs)]
    have h1 : χ (x * (∏ i ∈ F, RestrictedProduct.mulSingle K i (x i))⁻¹) = 1 := by
      apply hχJ
      intro j
      rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, hpr]
      by_cases hj : j ∈ F
      · rw [if_pos hj, mul_inv_cancel]; exact one_mem _
      · rw [if_neg hj, inv_one, mul_one]
        by_cases hjU : j ∈ U
        · rw [hJK j hjU]
          by_contra h
          exact hj ((hF j).mpr ⟨h, hjU⟩)
        · exact hxJ j hjU
    rw [map_mul, hχP x hx, one_mul, map_inv, inv_eq_one, map_prod] at h1
    rw [finprod_eq_prod_of_mulSupport_subset (s := F) (t x)]
    · rw [← h1]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hχs i ((hF i).mp hi).2]
      exact if_pos ((hF i).mp hi).2
    · intro i hi
      refine Finset.mem_coe.mpr ((hF i).mpr ⟨fun h => hi (htK x i h), ?_⟩)
      by_contra h
      exact hi (if_neg h)
