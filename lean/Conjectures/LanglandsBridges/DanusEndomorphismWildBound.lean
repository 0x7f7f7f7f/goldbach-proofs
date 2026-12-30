import Mathlib

theorem Conjectures.LanglandsBridges.DanusEndomorphismWildBound : (by
  classical
  exact
    ∀ (J V : Type) [Group J] [Fintype J] [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ J V)
      (U : Submodule ℂ V) (A : Submodule ℂ (Module.End ℂ V)),
      (∀ x, x ∈ U ↔ ∀ g, ρ g x = x) →
      (∀ f, f ∈ A ↔ ∀ g, Commute f (ρ g)) →
      Module.finrank ℂ U ^ 2 ≤ Module.finrank ℂ A ∧
      Module.finrank ℂ (Module.End ℂ V) - Module.finrank ℂ A ≤
        2 * Module.finrank ℂ V * (Module.finrank ℂ V - Module.finrank ℂ U)) := by
  classical
  intro J V _ _ _ _ _ ρ U A hu ha
  let S : Module.End ℂ V := ∑ j, ρ j
  have h1 (g) : ρ g * S = S := by
    unfold S
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) ρ
  have h2 (g) : S * ρ g = S := by
    unfold S
    rw [Finset.sum_mul]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) ρ
  let P : V →ₗ[ℂ] U := S.codRestrict U (fun x => (hu _).mpr (fun g => by
    change (ρ g * S) x = S x
    rw [h1]))
  let F : Module.End ℂ U →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun f => U.subtype.comp (f.comp P)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf (f) : F f ∈ A := by
    apply (ha _).mpr
    intro g
    change F f * ρ g = ρ g * F f
    ext x
    change (f (P (ρ g x))).val = ρ g (f (P x)).val
    rw [(hu _).mp (f (P x)).property]
    have e : P (ρ g x) = P x := Subtype.ext (show (S * ρ g) x = S x by rw [h2])
    rw [e]
  have hP (x : U) : P x = (Fintype.card J : ℂ) • x := by
    apply Subtype.ext
    change (∑ j, ρ j) x.val = (Fintype.card J : ℂ) • x.val
    rw [Nat.cast_smul_eq_nsmul]; simp [LinearMap.sum_apply, (hu _).mp x.property]
  have hi : Function.Injective (F.codRestrict A hf) := by
    intro f g h
    have he : F f = F g := congrArg Subtype.val h
    apply LinearMap.ext; intro x
    have e : f (P x) = g (P x) := Subtype.ext (LinearMap.congr_fun he x.val)
    rw [hP, map_smul, map_smul] at e
    have hh : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa only [inv_smul_smul₀ hh] using congrArg (fun y : U => (Fintype.card J : ℂ)⁻¹ • y) e
  have h := LinearMap.finrank_le_finrank_of_injective hi
  unfold Module.End at *
  rw [Module.finrank_linearMap] at h
  rw [Module.finrank_linearMap, pow_two]
  refine ⟨h, ?_⟩
  rw [tsub_le_iff_right]
  have h₀ := U.finrank_le
  nlinarith [Nat.sub_add_cancel h₀, sq_nonneg (Module.finrank ℂ V - Module.finrank ℂ U),
    congrArg (fun z => z * Module.finrank ℂ V) (Nat.sub_add_cancel h₀),
    congrArg (fun z => z * Module.finrank ℂ U) (Nat.sub_add_cancel h₀),
    congrArg (fun z => z * (Module.finrank ℂ V - Module.finrank ℂ U)) (Nat.sub_add_cancel h₀)]
