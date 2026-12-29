import Mathlib



theorem Conjectures.LanglandsBridges.PinnedLegIsotypicExtensionAndRetract : (by
  classical
  exact
    ∀ (k G H Z V I : Type) [Field k] [CharZero k]
      [Group G] [Group H] [Group Z] [TopologicalSpace G]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V] [TopologicalSpace V]
      [Fintype I]
      (j : H →* G) (ρ : G →* (V ≃ₗ[k] V)) (σ : Z →* (V ≃ₗ[k] V))
      (W : I → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
      [∀ i, FiniteDimensional k (W i)]
      (τ : ∀ i, Z →* (W i ≃ₗ[k] W i))
      (L : ∀ i, Submodule k (W i →ₗ[k] V))
      (old : ∀ i, H →* (↥(L i) ≃ₗ[k] ↥(L i))),
      Function.Surjective j → (∀ v, Continuous fun g => ρ g v) →
      (∀ z h v, σ z (ρ (j h) v) = ρ (j h) (σ z v)) →
      (∀ i f, (f ∈ L i ↔ ∀ z x, f (τ i z x) = σ z (f x))) →
      (∀ i h f x, (old i h f).val x = ρ (j h) (f.val x)) →
      (Submodule.span k {v : V | ∃ i, ∃ f : ↥(L i), ∃ x : W i, f.val x = v} = ⊤) →
      (∀ z g v, σ z (ρ g v) = ρ g (σ z v)) ∧
      (∃! extend : (∀ i, G →* (↥(L i) ≃ₗ[k] ↥(L i))),
        (∀ i, (extend i).comp j = old i) ∧
        (∀ i g f x, (extend i g f).val x = ρ g (f.val x)) ∧
        ∀ i f x, Continuous (fun g => (extend i g f).val x)) ∧
      (Nontrivial V → ∃ i : I, 0 < Module.finrank k ↥(L i) ∧
        let D := Module.End k (W i)
        let act := fun (z : Z) (A : D) =>
          (τ i z).toLinearMap.comp (A.comp (τ i z).symm.toLinearMap)
        let inc := fun u : (k →ₗ[k] D) => ∀ z t, act z (u t) = u t
        let pr := fun v : (D →ₗ[k] k) => ∀ z A, v (act z A) = v A
        ∃ (u : k →ₗ[k] D) (v : D →ₗ[k] k),
          inc u ∧ pr v ∧ v.comp u = LinearMap.id ∧
          ∀ (C : Type) [CategoryTheory.Category.{0} C] (X Y : C)
            (up : (k →ₗ[k] D) → Quiver.Hom X Y)
            (down : (D →ₗ[k] k) → Quiver.Hom Y X)
            (unitMap : Module.End k k → Quiver.Hom X X),
            unitMap LinearMap.id = CategoryTheory.CategoryStruct.id X →
            (∀ a b, (inc a → pr b →
              CategoryTheory.CategoryStruct.comp (up a) (down b) = unitMap (b.comp a))) →
            CategoryTheory.CategoryStruct.comp (up u) (down v) =
              CategoryTheory.CategoryStruct.id X)) := by
  classical
  intro k G H Z V I _ _ _ _ _ _ _ _ _ _ _ j ρ σ W _ _ _ τ L old hj hcont hc hL hold hspan
  refine ⟨?_,?_,?_⟩
  · intro z g v
    obtain ⟨h,rfl⟩ := hj g
    exact hc z h v
  · have well (i : I) (a b : H) (hab : j a = j b) : old i a = old i b := by
      apply LinearEquiv.ext
      intro f
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      rw [hold,hold,hab]
    choose r hr using hj
    let R (i : I) : G →* (↥(L i) ≃ₗ[k] ↥(L i)) :=
      { toFun := fun g => old i (r g)
        map_one' := (well i (r 1) 1 (by rw [hr,map_one])).trans (map_one _)
        map_mul' := by
          intro a b
          rw [← map_mul]
          exact well i _ _ (by rw [hr,map_mul,hr,hr]) }
    have he (i : I) (g : G) (f : ↥(L i)) (x : W i) :
        (R i g f).val x = ρ g (f.val x) := by
      change (old i (r g) f).val x = _
      rw [hold,hr]
    have hext (i : I) : (R i).comp j = old i :=
      MonoidHom.ext (fun h => well i _ _ (hr (j h)))
    refine ⟨R,⟨hext,he,?_⟩,?_⟩
    · intro i f x
      simp_rw [he]
      exact hcont _
    · intro R' h
      funext i
      apply MonoidHom.ext
      intro g
      rw [← hr g]
      exact DFunLike.congr_fun ((h.1 i).trans (hext i).symm) (r g)
  · intro hV
    have hn : ∃ i, ∃ f : ↥(L i), ∃ x : W i, f.val x ≠ 0 := by
      by_contra! h
      have hb : (⊤ : Submodule k V) ≤ ⊥ := by
        rw [← hspan]
        apply Submodule.span_le.mpr
        rintro v ⟨i,f,x,rfl⟩
        exact (Submodule.mem_bot k).mpr (h i f x)
      exact top_ne_bot (le_antisymm hb bot_le)
    obtain ⟨i,f,x,hx⟩ := hn
    have hf : f ≠ 0 := by
      rintro rfl
      exact hx rfl
    have hx' : x ≠ 0 := by
      rintro rfl
      exact hx (map_zero _)
    have hw : 0 < Module.finrank k (W i) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx'⟩
    refine ⟨i,Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hf⟩,?_⟩
    intro D act inc pr
    let u : k →ₗ[k] D := (LinearMap.id : k →ₗ[k] k).smulRight LinearMap.id
    let v : D →ₗ[k] k := (Module.finrank k (W i) : k)⁻¹ • LinearMap.trace k (W i)
    have hu : inc u := by
      intro z t
      apply LinearMap.ext
      intro w
      change τ i z (t • ((τ i z).symm w)) = t • w
      rw [map_smul,LinearEquiv.apply_symm_apply]
    have hv : pr v := by
      intro z A
      have ht : LinearMap.trace k (W i) (act z A) = LinearMap.trace k (W i) A :=
        LinearMap.trace_conj' A (τ i z)
      simp only [v,LinearMap.smul_apply,ht]
    have hunit : v.comp u = LinearMap.id := by
      have hnz : (Module.finrank k (W i) : k) ≠ 0 := by exact_mod_cast hw.ne'
      apply LinearMap.ext
      intro a
      change (Module.finrank k (W i) : k)⁻¹ * LinearMap.trace k (W i)
        (a • (LinearMap.id : W i →ₗ[k] W i)) = a
      rw [map_smul,LinearMap.trace_id,smul_eq_mul,mul_comm a,inv_mul_cancel_left₀ hnz]
    refine ⟨u,v,hu,hv,hunit,?_⟩
    intro C _ X Y up down unitMap hid hcomp
    rw [hcomp u v hu hv,hunit,hid]

