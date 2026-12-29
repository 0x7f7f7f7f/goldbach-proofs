import Mathlib

theorem Conjectures.LanglandsBridges.V220Part2PinnedSatakeAnalytification : (by
  classical
  exact
    (∀ (G : Type) [Group G] (T : Subgroup G)
      (c : ℂˣ →* G) (g : G) (φ : MulAut G)
      (I : Type) [Fintype I] (a : I → G → ℂ)
      (E : Type) [AddCommGroup E] [Module ℂ E]
      (ad : G →* Module.End ℂ E) (e : I → E) (n : I → ℤ),
      (∀ x, φ x = g*x*g⁻¹) →
      (∀ x, ((∀ t, x*c t = c t*x) → x ∈ T)) →
      (∀ x ∈ T, ((∀ i, a i x = 1) → ∀ y, x*y = y*x)) →
      (∀ x ∈ T, ∀ i, ad x (e i) = a i x • e i) →
      LinearIndependent ℂ e → (∀ i, n i ≠ 0) →
      (∀ t, φ (c t) = c t) →
      ad g (∑ i, (n i : ℂ) • e i) = ∑ i, (n i : ℂ) • e i →
      (∀ i, a i g = 1) ∧ (∀ x, φ x = x)) ∧
    (∀ (G : Type) [Group G] (φ : MulAut G),
      (∀ x : G, ((∀ y, x*y = y*x) → x = 1)) →
      (∃ g, ∀ x, φ x = g*x*g⁻¹) → ∃! g, ∀ x, φ x = g*x*g⁻¹) ∧
    ∀ (D C U : Type) [CategoryTheory.Category.{0} D]
      [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} U]
      (L R : CategoryTheory.Functor D C) (H : CategoryTheory.Functor C U)
      (v : CategoryTheory.Iso (L.comp H) (R.comp H)),
      (∀ X Y, Function.Injective (fun f : Quiver.Hom X Y => H.map f)) →
      (∀ i, ∃ u : CategoryTheory.Iso (L.obj i) (R.obj i), H.map u.hom = v.hom.app i) →
      ∃! w : CategoryTheory.Iso L R,
        (∀ i, H.map (w.hom.app i) = v.hom.app i) ∧
        (∀ i j (f : Quiver.Hom (L.obj i) (L.obj j)) (a : Quiver.Hom (R.obj i) (R.obj j)),
          (CategoryTheory.CategoryStruct.comp (H.map f) (v.hom.app j) =
            CategoryTheory.CategoryStruct.comp (v.hom.app i) (H.map a) →
            CategoryTheory.CategoryStruct.comp f (w.hom.app j) =
              CategoryTheory.CategoryStruct.comp (w.hom.app i) a))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro G _ T c g φ I _ a E _ _ ad e n hφ hT hz had he hn hc hfix
    have hg : g ∈ T := by
      apply hT
      intro t
      have h := hc t
      rw [hφ] at h
      exact mul_inv_eq_iff_eq_mul.mp h
    simp only [map_sum, map_smul, had g hg, smul_smul] at hfix
    have ha (i : I) : a i g = 1 := by
      have h := (Fintype.linearIndependent_iffₛ.mp he)
        (fun j => (n j : ℂ) * a j g) (fun j => (n j : ℂ)) hfix i
      exact mul_left_cancel₀ (show (n i : ℂ) ≠ 0 by exact_mod_cast hn i)
        (h.trans (mul_one _).symm)
    exact ⟨ha, fun x => by rw [hφ, hz g hg ha x, mul_inv_cancel_right]⟩
  · intro G _ φ hz h
    obtain ⟨g, hg⟩ := h
    refine ⟨g, hg, ?_⟩
    intro x hx
    symm
    apply inv_mul_eq_one.mp
    apply hz
    intro y
    have h := (hg y).symm.trans (hx y)
    calc
      g⁻¹ * x * y = g⁻¹ * (x * y * x⁻¹) * x := by group
      _ = g⁻¹ * (g * y * g⁻¹) * x := by rw [h]
      _ = y * (g⁻¹ * x) := by group
  · intro D C U _ _ _ L R H v hinj hlift
    choose u hu using hlift
    have hsq (i j : D) (f : Quiver.Hom (L.obj i) (L.obj j))
        (a : Quiver.Hom (R.obj i) (R.obj j))
        (h : CategoryTheory.CategoryStruct.comp (H.map f) (v.hom.app j) =
          CategoryTheory.CategoryStruct.comp (v.hom.app i) (H.map a)) :
        CategoryTheory.CategoryStruct.comp f (u j).hom =
          CategoryTheory.CategoryStruct.comp (u i).hom a := by
      apply hinj
      dsimp only
      rw [H.map_comp, H.map_comp, hu, hu]
      exact h
    let w := CategoryTheory.NatIso.ofComponents u (fun {i j} f =>
      hsq i j (L.map f) (R.map f) (v.hom.naturality f))
    refine ⟨w, ⟨hu, hsq⟩, ?_⟩
    intro w' hw'
    apply CategoryTheory.Iso.ext
    apply CategoryTheory.NatTrans.ext
    funext i
    exact hinj _ _ ((hw'.1 i).trans (hu i).symm)
