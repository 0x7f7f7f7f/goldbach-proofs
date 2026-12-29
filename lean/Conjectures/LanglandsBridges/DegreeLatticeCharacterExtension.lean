import Mathlib
namespace Latt
theorem extend {k U B : Type} [Field k] [IsAlgClosed k] [CommGroup U] [CommGroup B]
    (i : U →* B) (η : U →* kˣ) (hi : Function.Injective i) : ∃ χ : B →* kˣ, ∀ u, χ (i u) = η u := by
  let : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul.val) (Nat.pos_of_ne_zero hn)
    have h : z ≠ 0 := by
      intro he
      rw [he,zero_pow hn] at hz
      exact a.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z h), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    change (((Units.mk0 z h)^n : kˣ) : k) = _
    rw [Units.val_pow_eq_pow_val]
    exact hz)
  let : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨χ,hχ⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive i) hi (MonoidHom.toAdditive η)
  exact ⟨MonoidHom.toAdditive.symm χ, fun u => DFunLike.congr_fun hχ (Additive.ofMul u)⟩
end Latt
namespace Latt
theorem count {A D : Type} [CommGroup A] [CommGroup D] (d : A →* D) (J L : Subgroup A)
    (hd : Function.Surjective d) (hj : J ≤ d.ker)
    (hl : ∀ x : A, x ∈ L → d x = 1 → x = 1) :
    Nat.card (A ⧸ (J ⊔ L)) =
    Nat.card (d.ker ⧸ J.subgroupOf d.ker) * Nat.card (D ⧸ L.map d) := by
  have h : (J ⊔ L) ⊓ d.ker = J := by
    refine le_antisymm ?_ (le_inf le_sup_left hj)
    intro x hx
    obtain ⟨hxl,hxk⟩ := Subgroup.mem_inf.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup.mp hxl
    have hdb : d b = 1 := by
      have hda : d a = 1 := hj ha
      have hdb' : d (a*b) = 1 := hxk
      rwa [map_mul,hda,one_mul] at hdb'
    rwa [hl b hb hdb,mul_one]
  have h' : (L.map d).comap d = (J ⊔ L) ⊔ d.ker := by
    rw [Subgroup.comap_map_eq,sup_comm J L,sup_assoc,sup_eq_right.mpr hj]
  change (J ⊔ L).index = J.relIndex d.ker * (L.map d).index
  rw [← (L.map d).index_comap_of_surjective hd,h',
    ← Subgroup.relIndex_mul_index (show J ⊔ L ≤ (J ⊔ L) ⊔ d.ker from le_sup_left),
    Subgroup.relIndex_sup_left,← Subgroup.inf_relIndex_right (J ⊔ L) d.ker,h]
end Latt
namespace Latt
theorem factor {U B V : Type} [CommGroup U] [CommGroup B] [CommGroup V]
    (i : U →* B) (η : U →* V) (hi : ∀ u, i u = 1 → η u = 1) :
    ∃ ρ : i.range →* V, ∀ u, ρ (i.rangeRestrict u) = η u := by
  classical
  choose f hf using (show ∀ b : i.range, ∃ u, i u = b.val from fun b => b.property)
  have aux (u v : U) (h : i u = i v) : η u = η v := by
    apply div_eq_one.mp
    rw [← map_div]
    exact hi _ (by rw [map_div]; exact div_eq_one.mpr h)
  let ρ : i.range →* V := {
    toFun := fun b => η (f b)
    map_one' := hi _ (hf 1)
    map_mul' := fun b c => by
      rw [← map_mul]
      apply aux
      rw [hf, map_mul, hf, hf]
      rfl
  }
  exact ⟨ρ, fun u => aux _ _ (hf (i.rangeRestrict u))⟩
end Latt

theorem Conjectures.LanglandsBridges.DegreeLatticeCharacterExtension : (by
  classical
  exact
    ∀ (k U A D : Type) [Field k] [IsAlgClosed k]
      [CommGroup U] [CommGroup A] [CommGroup D]
      (i : U →* A) (d : A →* D) (η : U →* kˣ) (J L : Subgroup A),
      Function.Surjective d → (∀ u : U, d (i u) = 1) → J ≤ d.ker →
      (∀ x : A, x ∈ L → d x = 1 → x = 1) →
      Finite (d.ker ⧸ J.subgroupOf d.ker) → Finite (D ⧸ L.map d) →
      let n := Nat.card (d.ker ⧸ J.subgroupOf d.ker) * Nat.card (D ⧸ L.map d)
      Finite (A ⧸ (J ⊔ L)) ∧ Nat.card (A ⧸ (J ⊔ L)) = n ∧
        ((∀ u : U, i u ∈ J → η u = 1) ↔
          ∃ χ : (A →* kˣ), (J ⊔ L) ≤ χ.ker ∧
            (∀ u : U, χ (i u) = (η u)⁻¹) ∧
            (Set.range χ).Finite ∧ (∀ x : A, χ x ^ n = 1))) := by
  intro k U A D _ _ _ _ _ i d η J L hd hi hj hl hf hg n
  have e : Nat.card (A ⧸ (J ⊔ L)) = n := Latt.count d J L hd hj hl
  haveI fin : Finite (A ⧸ (J ⊔ L)) := Nat.finite_of_card_ne_zero (by
    rw [e]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  refine ⟨fin, e, ?_⟩
  constructor
  · intro h
    let q := QuotientGroup.mk' (J ⊔ L)
    let b := q.comp i
    have hb (u : U) (hu : b u = 1) : η u = 1 := by
      have hu' : i u ∈ J ⊔ L := (QuotientGroup.eq_one_iff (i u)).mp hu
      obtain ⟨y,hy,z,hz,he⟩ := Subgroup.mem_sup.mp hu'
      have hy' : d y = 1 := hj hy
      have hz' := hi u
      rw [← he, map_mul, hy', one_mul] at hz'
      apply h
      rwa [← he,hl z hz hz',mul_one]
    obtain ⟨ρ,hρ⟩ := Latt.factor b η hb
    obtain ⟨φ,hφ⟩ := Latt.extend b.range.subtype ρ Subtype.val_injective
    refine ⟨(φ⁻¹).comp q, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hq : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,hq,map_one]
    · intro u
      change (φ (b.range.subtype (b.rangeRestrict u)))⁻¹ = _
      rw [hφ,hρ]
    · apply (Set.finite_range (⇑(φ⁻¹))).subset
      rintro _ ⟨x,rfl⟩
      exact ⟨q x,rfl⟩
    · intro x
      rw [MonoidHom.comp_apply, ← map_pow, ← e, pow_card_eq_one', map_one]
  · rintro ⟨χ,hχ,he,_,_⟩ u hu
    have h : χ (i u) = 1 := hχ (Subgroup.mem_sup_left hu)
    rw [he,inv_eq_one] at h
    exact h
