import Mathlib

theorem Conjectures.LanglandsBridges.RatioGraphConstantQuotient : (by
  classical
  exact
    ∀ (X Y Z : Type) [CategoryTheory.Category.{0} X]
      [CategoryTheory.Category.{0} Y] [CategoryTheory.Category.{0} Z]
      [CategoryTheory.Abelian X] [CategoryTheory.Abelian Y] [CategoryTheory.Abelian Z]
      (i : CategoryTheory.Functor Y X) (j : CategoryTheory.Functor Z Y)
      (R : X) (B : Y) (A : Z),
      let epi := fun {C : Type} [CategoryTheory.Category.{0} C] {a b : C}
          (f : Quiver.Hom a b) => ∀ (c : C) (u v : Quiver.Hom b c),
            (CategoryTheory.CategoryStruct.comp f u =
             CategoryTheory.CategoryStruct.comp f v → u = v)
      let mono := fun {C : Type} [CategoryTheory.Category.{0} C] {a b : C}
          (f : Quiver.Hom a b) => ∀ (c : C) (u v : Quiver.Hom c a),
            (CategoryTheory.CategoryStruct.comp u f =
             CategoryTheory.CategoryStruct.comp v f → u = v)
      let closed := fun {C D : Type} [CategoryTheory.Category.{0} C]
          [CategoryTheory.Category.{0} D] (F : CategoryTheory.Functor C D) =>
        (∀ (a b : C) (f : Quiver.Hom a b), (epi f → epi (F.map f))) ∧
        ∀ (a : C) (b : D) (f : Quiver.Hom b (F.obj a)), (mono f →
          ∃ (t : C) (g : Quiver.Hom t a) (e : Quiver.Hom b (F.obj t))
            (d : Quiver.Hom (F.obj t) b),
            CategoryTheory.CategoryStruct.comp e d = CategoryTheory.CategoryStruct.id b ∧
            CategoryTheory.CategoryStruct.comp d e = CategoryTheory.CategoryStruct.id (F.obj t) ∧
            f = CategoryTheory.CategoryStruct.comp e (F.map g))
      closed i → closed j →
      ∀ (u : Quiver.Hom R (i.obj B)) (v : Quiver.Hom B (j.obj A)),
        (∀ T : Y, Function.Bijective (fun f : Quiver.Hom B T =>
          CategoryTheory.CategoryStruct.comp u (i.map f))) →
        (∀ T : Z, Function.Bijective (fun f : Quiver.Hom A T =>
          CategoryTheory.CategoryStruct.comp v (j.map f))) →
        epi u ∧ epi v ∧ epi (CategoryTheory.CategoryStruct.comp u (i.map v)) ∧
        ∀ (g r b : ℕ) (a N n h q d t s : ℤ) (c R₀ : ℝ)
          (ι : Type) [Fintype ι] (y : ι) (μ : Z → ι → ℕ) (p : Z)
          (pr : Quiver.Hom A p) (D : Y → ℕ) (e : ι → ℕ),
          1 < g → 30 < r → 0 < b → 0 < c → 15 ≤ R₀ →
          let w := 2*g-2
          let m := r*w
          let SE := N + (m : ℤ) + n - d + h
          let idx := n-1-d+q-s
          a = (m : ℤ)+1-g → t = h+s →
          epi pr →
          (∀ (U V : Z) (f : Quiver.Hom U V), (epi f → μ V y ≤ μ U y)) →
          (∀ (U V : Y) (f : Quiver.Hom U V), (epi f → D V ≤ D U)) →
          e y = 1 → D (j.obj A) = ∑ l : ι, μ A l * e l →
          let bound := (b : ℝ)*c*R₀^m / (r : ℝ)^(125*w)
          bound ≤ (μ p y : ℝ) →
          bound ≤ (μ A y : ℝ) ∧ bound ≤ (D B : ℝ) ∧
            SE+q+1-a-t-a = N + (m : ℤ) + idx + 2 - 2*a) := by
  classical
  intro X Y Z _ _ _ _ _ _ i j R B A epi mono closed hi hj u v hu hv
  have main {C D : Type} [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
      [CategoryTheory.Abelian D] (F : CategoryTheory.Functor C D) (hF : closed F)
      (W : D) (L : C) (a : Quiver.Hom W (F.obj L))
      (ha : ∀ T : C, Function.Bijective (fun f : Quiver.Hom L T =>
        CategoryTheory.CategoryStruct.comp a (F.map f))) : epi a := by
    obtain ⟨t, g, e, d, _, hde, he⟩ := hF.2 L _ (CategoryTheory.Limits.image.ι a)
      (fun _ _ _ h => (CategoryTheory.cancel_mono _).mp h)
    obtain ⟨f,hf⟩ := (ha t).2
      (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.factorThruImage a) e)
    change CategoryTheory.CategoryStruct.comp a (F.map f) = _ at hf
    have hfg : CategoryTheory.CategoryStruct.comp f g = CategoryTheory.CategoryStruct.id L := by
      apply (ha L).1
      dsimp only
      rw [F.map_comp, ← CategoryTheory.Category.assoc, hf, CategoryTheory.Category.assoc,
        ← he, CategoryTheory.Limits.image.fac, F.map_id, CategoryTheory.Category.comp_id]
    have hg : epi g := by
      intro T x y h
      have k := congrArg (fun l => CategoryTheory.CategoryStruct.comp f l) h
      rwa [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc, hfg,
        CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp] at k
    intro T x y h
    rw [← CategoryTheory.Limits.image.fac a] at h
    rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc] at h
    have hh := (CategoryTheory.cancel_epi (CategoryTheory.Limits.factorThruImage a)).mp h
    rw [he, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc] at hh
    have hh' := congrArg (fun l => CategoryTheory.CategoryStruct.comp d l) hh
    rw [← CategoryTheory.Category.assoc d e, ← CategoryTheory.Category.assoc d e, hde,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp] at hh'
    exact hF.1 _ _ g hg T x y hh'
  have eu := main i hi R B u hu
  have ev := main j hj B A v hv
  refine ⟨eu,ev,?_,?_⟩
  · intro T x y h
    rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc] at h
    exact hi.1 _ _ v ev T x y (eu T _ _ h)
  intro g r b a N n h q d t s c R₀ ι _ y μ p pr D e hg hr hb hc hR w m SE idx ha ht hp hm hD he hs bound hl
  have h1 : bound ≤ (μ A y : ℝ) := hl.trans (by exact_mod_cast hm _ _ pr hp)
  have h2 : μ A y ≤ D B := by
    apply le_trans _ (hD _ _ v ev)
    rw [hs]
    simpa only [he, mul_one] using (Finset.single_le_sum
      (f := fun l => μ A l * e l) (fun l _ => Nat.zero_le _) (Finset.mem_univ y))
  refine ⟨h1, h1.trans (by exact_mod_cast h2), ?_⟩
  dsimp only [SE,idx]
  omega
