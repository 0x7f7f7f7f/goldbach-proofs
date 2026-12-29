import Mathlib

open CategoryTheory CategoryTheory.Limits

private theorem br29_pull {C : Type} [Category.{0} C] [Abelian C] {X M Y I : C}
    (u : X ⟶ M) (v : M ⟶ Y) (r : X ⟶ I) (j : I ⟶ Y)
    (eq : u ≫ v = r ≫ j)
    (hr : ∀ Z : C, ∀ f g : I ⟶ Z, r ≫ f = r ≫ g → f = g)
    (hj : ∀ Z : C, ∀ f g : Z ⟶ I, f ≫ j = g ≫ j → f = g) :
    ∃ Z : C, ∃ (a : Z ⟶ M) (b : Z ⟶ I),
      (∀ W : C, ∀ f g : W ⟶ Z, f ≫ a = g ≫ a → f = g) ∧
      (∀ W : C, ∀ f g : I ⟶ W, b ≫ f = b ≫ g → f = g) := by
  letI : Mono j := ⟨fun {Z} => hj Z⟩
  refine ⟨pullback v j,pullback.fst v j,pullback.snd v j,?_,?_⟩
  · intro W f g h
    exact (cancel_mono (pullback.fst v j)).mp h
  · intro W f g h
    apply hr W f g
    have hf := pullback.lift_snd (f := v) (g := j) u r eq
    rw [← hf,Category.assoc,Category.assoc,h]

set_option maxHeartbeats 2100000 in

theorem Conjectures.LanglandsBridges.CriticalAbelConfigurationPoint : (by
  classical
  exact
    ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Abelian C],
      let H : C → C → Type := fun X Y => Quiver.Hom X Y
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      let mono := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Z X), (c g f = c h f → g = h)
      let epi := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Y Z), (c f g = c f h → g = h)
      ∀ (S : Type) [Fintype S] (point : S) (mult : C → S → ℕ) (χ : S → ℕ)
        (X Y M I : C) (u : H X M) (v : H M Y) (r : H X I) (j : H I Y),
        (∀ A B (f : H A B), (mono f → ∀ i, mult A i ≤ mult B i)) →
        (∀ A B (f : H A B), (epi f → ∀ i, mult B i ≤ mult A i)) →
        χ point = 1 → mult M point = 1 →
        (∀ i, (mult M i ≠ 0 → i ≠ point → χ i = 0)) →
        c u v = c r j → epi r → mono j →
        ∀ (E : Type) [Field E] [CharZero E] (b p q z y : ℕ),
          let V := fun n : ℕ => Fin n → E
          let W := (Fin b → Fin b) → E
          let signed := fun (f : W) (x : Fin b → Fin b) =>
            ∑ σ : Equiv.Perm (Fin b), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) * f (x ∘ σ)
          ∀ (cmp : V q →ₗ[E] V z) (push : V p →ₗ[E] V q) (ord : V p →ₗ[E] W)
            (pull : V z →ₗ[E] V y) (inc : W →ₗ[E] V y),
            0 < b → Function.Surjective push → Function.Surjective ord →
            Function.Injective pull → Function.Injective inc →
            (∀ x, pull (cmp (push x)) = inc (signed (ord x))) →
            Module.finrank E ↥(LinearMap.range cmp) = ∑ i, mult I i * χ i →
            (∃ Z : C, ∃ (a : H Z M) (d : H Z I), mono a ∧ epi d) ∧
            (∀ i, mult I i ≤ mult M i) ∧
            mult I point = 1 ∧
            (∀ i, (mult I i ≠ 0 → i ≠ point → χ i = 0)) ∧
            Module.finrank E ↥(LinearMap.range cmp) = 1) := by
  classical
  intro C _ _ H c mono epi S _ point mult χ X Y M I u v r j hm he hp hM hχ eq hr hj
  intro E _ _ b p q z y V W signed cmp push ord pull inc _ _ hord _ hinc hrel hdim
  have sub : ∃ Z : C, ∃ (a : H Z M) (d : H Z I), mono a ∧ epi d :=
    br29_pull u v r j eq hr hj
  have le (i : S) : mult I i ≤ mult M i := by
    obtain ⟨Z,a,d,ha,hd⟩ := sub
    exact (he Z I d hd i).trans (hm Z M a ha i)
  have off (i : S) (hi : mult I i ≠ 0) (hne : i ≠ point) : χ i = 0 :=
    hχ i (by have := le i; omega) hne
  have rank : Module.finrank E ↥(LinearMap.range cmp) = mult I point := by
    rw [hdim,Finset.sum_eq_single point]
    · rw [hp,mul_one]
    · intro i _ hi
      by_cases h : mult I i = 0
      · rw [h,zero_mul]
      · rw [off i h hi,mul_zero]
    · simp
  let f : W := fun x => if x = id then 1 else 0
  have hsign : signed f id = 1 := by
    dsimp only [signed]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin b))]
    · have he : (id ∘ (⇑(1 : Equiv.Perm (Fin b)))) = (id : Fin b → Fin b) := rfl
      rw [he]
      simp [f]
    · intro σ _ hσ
      have hn : id ∘ ⇑σ ≠ (id : Fin b → Fin b) :=
        fun h => hσ (Equiv.ext fun i => congrFun h i)
      simp only [f,if_neg hn,mul_zero]
    · simp
  obtain ⟨x,hx⟩ := hord f
  have hn : cmp (push x) ≠ 0 := by
    intro h
    have hh := hrel x
    rw [h,map_zero,hx] at hh
    have hs : signed f = 0 := hinc (hh.symm.trans (map_zero inc).symm)
    have hz := congrFun hs id
    rw [hsign] at hz
    exact one_ne_zero hz
  have hpos : 0 < Module.finrank E ↥(LinearMap.range cmp) := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨cmp (push x),push x,rfl⟩,?_⟩
    exact fun h => hn (congrArg Subtype.val h)
  have hpoint : mult I point = 1 := by
    have := le point
    omega
  exact ⟨sub,le,hpoint,off,rank.trans hpoint⟩

