import Mathlib

theorem Conjectures.LanglandsBridges.V223Part3RealTransverseGraph : (by
  classical
  exact
    ∀ (T Z : Type) [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
      [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
      (L : Submodule ℝ ((T × Z) × (T × Z))),
      let B := fun x y : T × Z => inner ℝ x.1 y.1 + inner ℝ x.2 y.2
      (∀ x ∈ L, ∀ y ∈ L, B x.1 y.2 = B y.1 x.2) →
      Module.finrank ℝ L = Module.finrank ℝ (T × Z) →
      (∀ x ∈ L, (x.1, (0 : T × Z)) ∈ L ∧ x.1.1 = 0) →
      let graph := fun a : T × Z => ((a.1, (-2:ℝ) • a.2), ((0:T),a.2))
      ∀ x : (T × Z) × (T × Z), ∃! a : T × Z, x - graph a ∈ L) := by
  classical
  intro T Z _ _ _ _ _ _ L B hiso hdim hst graph x
  let Γ : (T × Z) →ₗ[ℝ] ((T × Z) × (T × Z)) :=
    ((LinearMap.fst ℝ T Z).prod ((-2:ℝ) • LinearMap.snd ℝ T Z)).prod ((0 : (T × Z) →ₗ[ℝ] T).prod (LinearMap.snd ℝ T Z))
  have hΓ : ∀ a, Γ a = graph a := fun a => rfl
  let q : (T × Z) →ₗ[ℝ] (((T × Z) × (T × Z)) ⧸ L) := L.mkQ.comp Γ
  have hinj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h1 : graph a ∈ L := (Submodule.Quotient.mk_eq_zero L).1 ha
    obtain ⟨h2, h3⟩ := hst _ h1
    have h4 := hiso _ h2 _ h1
    have h5 : inner ℝ a.1 (0:T) + inner ℝ ((-2:ℝ) • a.2) a.2 = inner ℝ a.1 (0:T) + inner ℝ ((-2:ℝ) • a.2) (0:Z) := h4
    rw [inner_zero_right, inner_zero_right, zero_add, add_zero, real_inner_smul_left] at h5
    have h6 : inner ℝ a.2 a.2 = (0:ℝ) := by linarith
    exact Prod.ext h3 (inner_self_eq_zero.1 h6)
  have hfin : Module.finrank ℝ (T × Z) = Module.finrank ℝ (((T × Z) × (T × Z)) ⧸ L) := by
    have h1 := L.finrank_quotient_add_finrank
    rw [hdim, Module.finrank_prod (M := T × Z)] at h1
    omega
  have hsurj : Function.Surjective q := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
  obtain ⟨a, ha⟩ := hsurj (L.mkQ x)
  refine ⟨a, (Submodule.Quotient.eq L).1 ha.symm, fun b hb => hinj ?_⟩
  rw [ha]
  exact ((Submodule.Quotient.eq L).2 hb).symm
