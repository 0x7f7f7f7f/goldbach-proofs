import Mathlib

theorem Conjectures.LanglandsBridges.V2CentralLatticeUntwisting : (by
  classical
  exact
    ∀ (G A L V : Type) [Group G] [CommGroup A] [CommGroup L]
      [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ G V) (d : G →* A) (z : L →* G) (ω : L →* ℂˣ),
      Function.Injective (d.comp z) →
      (∀ l v, π (z l) v = (ω l : ℂ) • v) →
      ∃ (χ : A →* ℂˣ) (σ : Representation ℂ G V),
        χ.comp (d.comp z) = ω ∧
        (∀ g v, σ g v = ((χ (d g))⁻¹ : ℂˣ).val • π g v) ∧
        (∀ l v, σ (z l) v = v) ∧
        (∀ K : Subgroup G, K ≤ d.ker → ∀ v,
          ((∀ g ∈ K, σ g v = v) ↔ (∀ g ∈ K, π g v = v))) ∧
        (∀ U : Submodule ℂ V,
          ((∀ g v, v ∈ U → σ g v ∈ U) ↔ (∀ g v, v ∈ U → π g v ∈ U)))) := by
  classical
  intro G A L V _ _ _ _ _ π d z ω hi hπ
  letI : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have x0 : x ≠ 0 := by
      rintro rfl
      exact a.toMul.ne_zero (by rw [← hx,zero_pow hn])
    refine ⟨Additive.ofMul (Units.mk0 x x0),?_⟩
    apply Additive.toMul.injective
    change (Units.mk0 x x0)^n = a.toMul
    exact Units.ext (by simpa using hx))
  letI := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (d.comp z)) (fun _ _ h => Additive.toMul.injective (hi h))
    (MonoidHom.toAdditive ω)
  let χ := MonoidHom.toAdditive.symm f
  have hχ (l : L) : χ (d (z l)) = ω l := DFunLike.congr_fun hf (Additive.ofMul l)
  let σ : Representation ℂ G V :=
    { toFun := fun g => ((χ (d g))⁻¹).val • π g
      map_one' := by simp
      map_mul' := by
        intro a b
        ext v
        simp [map_mul,Module.End.mul_apply,smul_smul,mul_comm] }
  refine ⟨χ,σ,MonoidHom.ext hχ,fun _ _ => rfl,?_,?_,?_⟩
  · intro l v
    simp [σ,hχ,hπ,smul_smul]
  · intro K hK v
    have hk (g : G) (hg : g ∈ K) : σ g v = π g v := by
      have he : d g = 1 := hK hg
      simp [σ,he]
    exact ⟨fun h g hg => (hk g hg).symm.trans (h g hg),
      fun h g hg => (hk g hg).trans (h g hg)⟩
  · intro U
    constructor
    · intro h g v hv
      have H := U.smul_mem (χ (d g)).val (h g v hv)
      simpa [σ,smul_smul] using H
    · intro h g v hv
      exact U.smul_mem ((χ (d g))⁻¹).val (h g v hv)
