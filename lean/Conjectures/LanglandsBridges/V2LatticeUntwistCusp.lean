import Mathlib

theorem Conjectures.LanglandsBridges.V2LatticeUntwistCusp : (by
  classical
  exact
    ∀ (G Λ J : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CommGroup Λ] [IsMulTorsionFree Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
      (d : G →* Λ) (Ξ : Subgroup G) (ω : Ξ →* ℂˣ)
      (P : J → Subgroup G) (m : J → ℕ) (u : ∀ j, Fin (m j) → P j)
      (w : ∀ j, Fin (m j) → ℂ),
      Continuous d → Set.InjOn d Ξ → (∀ j, P j ≤ d.ker) →
      let cusp := fun f : G → ℂ => ∀ j g, ∑ i, w j i * f ((u j i).val * g) = 0
      ∃ χ : Λ →* ℂˣ,
        (∀ z : Ξ, χ (d z.val) = ω z) ∧
        (∀ K : Subgroup G, IsCompact (K : Set G) → ∀ a ∈ K, χ (d a) = 1) ∧
        ∃ E : (G → ℂ) ≃ₗ[ℂ] (G → ℂ),
          (∀ f g, E f g = f g / (χ (d g) : ℂ)) ∧
          ∀ f, (cusp (E f) ↔ cusp f) ∧
            ((∀ z : Ξ, ∀ g, E f (g*z.val) = E f g) ↔
             ∀ z : Ξ, ∀ g, f (g*z.val) = (ω z : ℂ) * f g)) := by
  classical
  intro G Λ J _ _ _ _ _ _ _ d Ξ ω P m u w hd hi hp cusp
  let f := d.comp Ξ.subtype
  have hf : Function.Injective f := fun x y h => Subtype.ext (hi x.property y.property h)
  letI : CommGroup Ξ := { (inferInstance : Group Ξ) with mul_comm := fun x y => hf (by rw [map_mul,map_mul,mul_comm]) }
  letI : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn x
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x.toMul.val (Nat.pos_of_ne_zero hn)
    have h0 : z ≠ 0 := by rintro rfl; rw [zero_pow hn] at hz; exact x.toMul.ne_zero hz.symm
    exact ⟨Additive.ofMul (Units.mk0 z h0), Additive.toMul.injective (Units.ext (by simpa using hz))⟩)
  letI : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom f.toAdditive
    (fun x y h => Additive.toMul.injective (hf h)) ω.toAdditive
  let χ : Λ →* ℂˣ := g.toMultiplicative
  have he (z : Ξ) : χ (d z.val) = ω z := congrArg Additive.toMul (DFunLike.congr_fun hg (Additive.ofMul z))
  let E : (G → ℂ) ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := fun f g => f g / (χ (d g) : ℂ)
      invFun := fun f g => f g * (χ (d g) : ℂ)
      left_inv := by intro f;ext x;simp
      right_inv := by intro f;ext x;simp
      map_add' := by intros;ext x;simp [add_div]
      map_smul' := by intros;ext x;simp [mul_div_assoc] }
  refine ⟨χ,he,?_,E,fun _ _ => rfl,fun f => ⟨?_,?_⟩⟩
  · intro K hk a ha
    haveI : Finite (K.map d) := (hk.image hd).finite_of_discrete.to_subtype
    obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite (⟨d a,a,ha,rfl⟩ : K.map d)).exists_pow_eq_one
    have h : d a = 1 := eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right _) (by rw [one_pow];exact congrArg (fun x : K.map d => x.val) he)
    rw [h,map_one]
  · unfold cusp
    apply forall_congr'
    intro j
    apply forall_congr'
    intro x
    have hh (i) : d (u j i).val = 1 := hp j (u j i).property
    simp [E,map_mul,hh,← mul_div_assoc,← Finset.sum_div]
  · apply forall_congr'
    intro z
    apply forall_congr'
    intro x
    change f _ / _ = f _ / _ ↔ _
    rw [map_mul,map_mul,he,Units.val_mul]
    field_simp
