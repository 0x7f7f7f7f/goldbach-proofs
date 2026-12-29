import Mathlib

theorem Conjectures.LanglandsBridges.CanonicalLinePerversityViaFibreSupport : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (C D A : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Category.{0} A]
      (inc : CategoryTheory.Functor C D) (push : CategoryTheory.Functor C A)
      (X Y W : Type) (i : X → W) (p : X → Y)
      (dimW : W → ℤ) (dimY : Y → ℤ)
      (n : D → ℤ → W → ℕ) (m : A → ℤ → Y → ℕ)
      (row : C → ℤ → Y → ℕ → ℕ),
      let V := fun d : ℕ => Fin d → k
      let H := fun R S : D => Quiver.Hom R S
      let c : {R S T : D} → H R S → H S T → H R T :=
        fun {R S T} f g => CategoryTheory.CategoryStruct.comp f g
      let e := fun R : D => CategoryTheory.CategoryStruct.id R
      ∀ test : ∀ R S : D, H R S → ∀ j w, V (n R j w) →ₗ[k] V (n S j w),
        (∀ R j w, test R R (e R) j w = LinearMap.id) →
        (∀ R S T (f : H R S) (g : H S T) j w,
          test R T (c f g) j w = (test S T g j w).comp (test R S f j w)) →
        (∀ R S : A, (Nonempty (CategoryTheory.Iso R S) →
          ∀ j y, m R j y = m S j y)) →
        (∀ x : X, dimW (i x) ≤ dimY (p x) + 1) →
        (∀ (Z : C) (j : ℤ) (y : Y) (a : ℕ) (b : ℤ),
          ((∀ x : X, (p x = y → n (inc.obj Z) j (i x) ≠ 0 →
            dimW (i x) ≤ dimY y + b)) →
            2 * b < (a : ℤ) → row Z j y a = 0)) →
        (∀ (Z : C) (h : ℤ) (y : Y),
          m (push.obj Z) h y ≤ ∑ a ∈ Finset.range 3, row Z (h - (a : ℤ)) y a) →
        ∀ (K : Bool → D) (L : Bool → C) (F : Bool → A),
          (∀ s j w, (n (K s) j w ≠ 0 → dimW w + j ≤ 0)) →
          (∀ s, ∃ (u : H (inc.obj (L s)) (K s)) (v : H (K s) (inc.obj (L s))),
            c u v = e (inc.obj (L s))) →
          (∀ s, Nonempty (CategoryTheory.Iso (push.obj (L s)) (F s))) →
          (∀ s j x, (n (inc.obj (L s)) j (i x) ≠ 0 → dimW (i x) + j ≤ 0)) ∧
          (∀ s j y a, (row (L s) j y a ≠ 0 →
            a ≤ 2 ∧ dimY y + j + (a : ℤ) ≤ 1)) ∧
          (∀ s j y, (m (F s) j y ≠ 0 → dimY y + j ≤ 1))) := by
  classical
  intro k _ _ C D A _ _ _ inc push X Y W i p dimW dimY n m row V H c e test
    hId hComp hIso hDim hRow hSum K L F hK hRet hF
  have hl (s j x) (hn : n (inc.obj (L s)) j (i x) ≠ 0) : dimW (i x) + j ≤ 0 := by
    apply hK s j (i x)
    intro hz
    obtain ⟨u,v,hu⟩ := hRet s
    have hc := hComp _ _ _ u v j (i x)
    rw [hu,hId] at hc
    let z : V (n (inc.obj (L s)) j (i x)) := fun _ => 1
    have he : test _ _ u j (i x) z = 0 := by
      funext a
      have := a.isLt
      omega
    have hf := LinearMap.congr_fun hc z
    rw [LinearMap.comp_apply,he,map_zero,LinearMap.id_apply] at hf
    let a : Fin (n (inc.obj (L s)) j (i x)) := ⟨0,Nat.pos_of_ne_zero hn⟩
    exact one_ne_zero (congrFun hf a)
  have hr (s j y a) (hn : row (L s) j y a ≠ 0) :
      a ≤ 2 ∧ dimY y + j + (a : ℤ) ≤ 1 := by
    have hb : (a : ℤ) ≤ 2 * 1 := le_of_not_gt fun h => hn
      (hRow (L s) j y a 1 (fun x hx _ => by rw [← hx]; exact hDim x) h)
    have hc : (a : ℤ) ≤ 2 * (-j - dimY y) := le_of_not_gt fun h => hn
      (hRow (L s) j y a (-j - dimY y) (fun x _ hnx => by
        have := hl s j x hnx
        omega) h)
    omega
  refine ⟨hl,hr,?_⟩
  intro s j y hn
  by_contra! h
  have hs := hSum (L s) j y
  rw [hIso _ _ (hF s),Finset.sum_eq_zero] at hs
  · exact hn (Nat.eq_zero_of_le_zero hs)
  · intro a _
    by_contra ha
    have := hr s (j - a) y a ha
    omega


