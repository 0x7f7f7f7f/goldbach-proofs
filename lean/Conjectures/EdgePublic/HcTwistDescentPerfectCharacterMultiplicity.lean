import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.EdgePublic.HcTwistDescentPerfectCharacterMultiplicity : (by
  classical
  exact (∀ (K A V : Type) [Group K] [CommGroup A] [Fintype A]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (J : Subgroup K) (f : J →* A) (u : K → A) (χ : J →* ℂˣ)
      (π : K →* (Module.End ℂ V)ˣ) (β : A →* (A →* ℂˣ))
      (q c d : ℕ) (b : ℂ),
    1 < q → 0 < c → Fintype.card A = q^(c*d) →
    Function.Surjective f → Function.Surjective u →
    (∀ a : A, a ≠ 1 → ∃ t : A, β a t ≠ 1) →
    (∀ j : J, f j = 1 → ∀ v : V, (π j.val : Module.End ℂ V) v = (χ j : ℂ) • v) →
    (∀ k : K, ∀ j : J, ∃ z : J,
      z.val = k * j.val * k⁻¹ * j.val⁻¹ ∧ f z = 1 ∧ χ z = β (u k) (f j)) →
    (Module.finrank ℂ V : ℂ) = b * (q:ℂ)^(c*d) →
    let E := fun ξ : A →* ℂˣ =>
      ⨅ j : J, (LinearMap.ker ((π j.val : Module.End ℂ V) -
        ((χ j * ξ (f j) : ℂˣ) : ℂ) • (LinearMap.id : V →ₗ[ℂ] V)) : Submodule ℂ V)
    (∃! ρ : A →* (Module.End ℂ V)ˣ, ∀ (j : J) (v : V),
      (ρ (f j) : Module.End ℂ V) v =
        ((χ j)⁻¹ : ℂˣ).val • (π j.val : Module.End ℂ V) v) ∧
    Function.Bijective β ∧
    (∀ k : K, ∀ ξ : A →* ℂˣ,
      (E ξ).map (π k : Module.End ℂ V) = E (ξ * (β (u k))⁻¹)) ∧
    (∀ ξ η : A →* ℂˣ, ∃ k : K, ξ * (β (u k))⁻¹ = η ∧
      (E ξ).map (π k : Module.End ℂ V) = E η) ∧
    (∀ ξ η : A →* ℂˣ, Module.finrank ℂ (E ξ) = Module.finrank ℂ (E η)) ∧
    Module.finrank ℂ V = q^(c*d) * Module.finrank ℂ (E 1) ∧
    b = (Module.finrank ℂ (E 1) : ℂ) ∧
    (∃ n : ℕ, b = (n : ℂ)))) := by
  classical
  intro K A V _ _ _ _ _ _ J f u χ π β q c d b hq _ hc hf hu hsep hker hcomm hb E
  let P : K →* Module.End ℂ V := (Units.coeHom _).comp π
  have pm (x y : K) (v : V) : P (x * y) v = P x (P y v) := by
    rw [map_mul]; rfl
  have pb (k : K) : Function.Bijective (P k) := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨P k⁻¹, ?_, ?_⟩
    · intro v
      rw [← pm, inv_mul_cancel, map_one]; rfl
    · intro v
      rw [← pm, mul_inv_cancel, map_one]; rfl
  let T : J →* (Module.End ℂ V)ˣ :=
    { toFun := fun j => Units.map (algebraMap ℂ (Module.End ℂ V)).toMonoidHom (χ j)⁻¹ * π j.val
      map_one' := by simp
      map_mul' := by
        intro i j
        apply Units.ext
        apply LinearMap.ext
        intro v
        change ((χ (i*j))⁻¹).val • P (i*j : J).val v =
          ((χ i)⁻¹).val • P i.val (((χ j)⁻¹).val • P j.val v)
        rw [Subgroup.coe_mul, pm, map_smul, map_mul, mul_inv, Units.val_mul, mul_smul] }
  have ht : f.ker ≤ T.ker := by
    intro j hj
    change T j = 1
    apply Units.ext
    apply LinearMap.ext
    intro v
    change ((χ j)⁻¹).val • (π j.val : Module.End ℂ V) v = v
    rw [hker j hj, ← mul_smul, Units.inv_mul, one_smul]
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  let ρ := f.liftOfRightInverse s hs ⟨T, ht⟩
  have hr (j : J) (v : V) : (ρ (f j) : Module.End ℂ V) v =
      ((χ j)⁻¹).val • P j.val v := by
    have h : ρ (f j) = T j := f.liftOfRightInverse_comp_apply s hs ⟨T, ht⟩ j
    rw [h]; rfl
  constructor
  · refine ⟨ρ, hr, ?_⟩
    intro σ hσ
    apply MonoidHom.ext
    intro a
    obtain ⟨j, rfl⟩ := hf a
    apply Units.ext
    exact LinearMap.ext fun v => (hσ j v).trans (hr j v).symm
  have hcard := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ
  let : Finite (A →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  have hβ : Function.Bijective β := by
    refine (Nat.bijective_iff_injective_and_card β).mpr ⟨?_, hcard.symm⟩
    intro x y h
    apply mul_inv_eq_one.mp
    by_contra hn
    obtain ⟨t, ht'⟩ := hsep _ hn
    apply ht'
    rw [map_mul, map_inv, h, mul_inv_cancel, MonoidHom.one_apply]
  refine ⟨hβ, ?_⟩
  have comm (k : K) (j : J) (v : V) :
      P k (P j.val v) = (β (u k) (f j)).val • P j.val (P k v) := by
    obtain ⟨z, hz, hz1, hzχ⟩ := hcomm k j
    rw [← hzχ, ← pm, ← pm, show k * j.val = z.val * (j.val * k) by rw [hz]; group,
      pm]
    exact hker z hz1 _
  have mem (ξ : A →* ℂˣ) (v : V) : v ∈ E ξ ↔
      ∀ j : J, P j.val v = (χ j * ξ (f j)).val • v := by
    simp only [E, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    rfl
  have transport (k : K) (ξ : A →* ℂˣ) :
      (E ξ).map (P k) = E (ξ * (β (u k))⁻¹) := by
    ext w
    obtain ⟨v, rfl⟩ := (pb k).2 w
    rw [Submodule.mem_map, mem]
    simp only [(pb k).1.eq_iff, exists_eq_right]
    rw [mem]
    apply forall_congr'
    intro j
    rw [← (pb k).1.eq_iff, comm, map_smul]
    let t := β (u k) (f j)
    change t • P j.val (P k v) = (χ j * ξ (f j)) • P k v ↔
      P j.val (P k v) = (χ j * (ξ (f j) * t⁻¹)) • P k v
    rw [← eq_inv_smul_iff, ← mul_smul,
      show t⁻¹ * (χ j * ξ (f j)) = χ j * (ξ (f j) * t⁻¹) by ac_rfl]
  have transit (ξ η : A →* ℂˣ) : ∃ k : K, ξ * (β (u k))⁻¹ = η ∧
      (E ξ).map (P k) = E η := by
    obtain ⟨a, ha⟩ := hβ.2 (η⁻¹ * ξ)
    obtain ⟨k, rfl⟩ := hu a
    have h : ξ * (β (u k))⁻¹ = η := by
      rw [ha]
      apply MonoidHom.ext
      intro a
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
      group
    exact ⟨k, h, by rw [transport, h]⟩
  refine ⟨transport, transit, ?_, ?_⟩
  · intro ξ η
    obtain ⟨k, _, hk⟩ := transit ξ η
    rw [← hk]
    exact (Submodule.equivMapOfInjective (P k) (pb k).1 _).finrank_eq
  let R : Representation ℂ A V := (Units.coeHom _).comp ρ
  have hi : R.invariants = E 1 := by
    ext v
    rw [Representation.mem_invariants, mem, hf.forall (p := fun a => R a v = v)]
    apply forall_congr'
    intro j
    change (ρ (f j) : Module.End ℂ V) v = v ↔ _
    rw [hr, MonoidHom.one_apply, mul_one]
    change (χ j)⁻¹ • P j.val v = v ↔ P j.val v = χ j • v
    rw [inv_smul_eq_iff]
  have hz (a : A) (ha : a ≠ 1) : R.character a = 0 := by
    obtain ⟨ξ, hξ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ ha
    obtain ⟨x, rfl⟩ := hβ.2 ξ
    obtain ⟨k, rfl⟩ := hu x
    obtain ⟨j, rfl⟩ := hf a
    let t := β (u k) (f j)
    have he : P k * P j.val * P k⁻¹ = t.val • P j.val := by
      ext v
      change P k (P j.val (P k⁻¹ v)) = t.val • P j.val v
      rw [comm]
      rw [← pm k k⁻¹, mul_inv_cancel, map_one]
      rfl
    have ht0 : LinearMap.trace ℂ V (P j.val) = 0 := by
      have e := congrArg (LinearMap.trace ℂ V) he
      rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel,
        map_one, one_mul, map_smul, smul_eq_mul] at e
      exact (mul_eq_zero.mp (show (t.val - 1) * LinearMap.trace ℂ V (P j.val) = 0 by
        rw [sub_mul, one_mul, ← e, sub_self])).resolve_left
          (sub_ne_zero.mpr fun h => hξ (Units.ext h))
    have er : R (f j) = ((χ j)⁻¹).val • P j.val := LinearMap.ext (hr j)
    rw [Representation.character, er, map_smul, ht0, smul_zero]
  have hn : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let : Invertible (Nat.card A : ℂ) := invertibleOfNonzero hn
  have avg := R.card_inv_mul_sum_char_eq_finrank
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun a _ h => hz a h),
    R.char_one, hi, inv_mul_eq_iff_eq_mul₀ hn, Nat.card_eq_fintype_card, hc] at avg
  have hd : Module.finrank ℂ V = q^(c*d) * Module.finrank ℂ (E 1) := by
    exact_mod_cast avg
  have be : b = (Module.finrank ℂ (E 1) : ℂ) := by
    apply mul_right_cancel₀ (show (q : ℂ)^(c*d) ≠ 0 from pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    rw [← hb, avg, Nat.cast_pow, mul_comm]
  exact ⟨hd, be, _, be⟩
