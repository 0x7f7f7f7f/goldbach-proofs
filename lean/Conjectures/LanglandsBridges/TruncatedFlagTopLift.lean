import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Data.Int.Basic

open CategoryTheory

theorem Conjectures.LanglandsBridges.TruncatedFlagTopLift : (by
  classical
  exact
    ∀ (X Y : Type) [CategoryTheory.Category.{0} X] [CategoryTheory.Category.{0} Y]
      (P : CategoryTheory.Functor X Y)
      (U : ℤ → CategoryTheory.Functor X X)
      (V : ℤ → CategoryTheory.Functor Y Y)
      (u : ∀ q A, Quiver.Hom ((U q).obj A) A)
      (v : ∀ q B, Quiver.Hom ((V q).obj B) B)
      (R Z : X) (M : Y),
      let H : X → X → Type := fun a b => Quiver.Hom a b
      let K : Y → Y → Type := fun a b => Quiver.Hom a b
      let c : {a b d : X} → H a b → H b d → H a d :=
        fun {a b d} f g => CategoryTheory.CategoryStruct.comp f g
      let e : {a b d : Y} → K a b → K b d → K a d :=
        fun {a b d} f g => CategoryTheory.CategoryStruct.comp f g
      ∀ (i : H Z R) (ρ : K (P.obj R) M)
        (back : K M (P.obj Z)),
        (∀ q A B (f : H A B), c ((U q).map f) (u q B) = c (u q A) f) →
        (∀ q A B (f : K A B), e ((V q).map f) (v q B) = e (v q A) f) →
        e back (e (P.map i) ρ) = CategoryTheory.CategoryStruct.id M →
        e (e (P.map i) ρ) back = CategoryTheory.CategoryStruct.id (P.obj Z) →
        (∀ q, ∃ (a : K ((V q).obj (P.obj Z)) (P.obj ((U q).obj Z)))
          (b : K (P.obj ((U q).obj Z)) ((V q).obj (P.obj Z))),
          e a b = CategoryTheory.CategoryStruct.id _ ∧
          e b a = CategoryTheory.CategoryStruct.id _ ∧
          e a (P.map (u q Z)) = v q (P.obj Z)) →
        ∀ (q : ℤ) (s : ℕ) (A : ℕ → CategoryTheory.Functor X X)
          (π : ∀ j B, H ((A (j+1)).obj B) ((A j).obj B))
          (top : ∀ j B, H ((A j).obj B) B),
          (∀ j B C (f : H B C),
            c ((A j).map f) (top j C) = c (top j B) f) →
          (∀ j : ℕ, (j < s → ∀ B, top (j+1) B = c (π j B) (top j B))) →
          (∃ l, c l (top 0 ((U q).obj Z)) =
            CategoryTheory.CategoryStruct.id ((U q).obj Z)) →
          (∀ j : ℕ, (j < s → ∃ l, c l (π j ((U q).obj Z)) =
            CategoryTheory.CategoryStruct.id ((A j).obj ((U q).obj Z)))) →
          ∃ L : K ((V q).obj M) (P.obj ((A s).obj ((U q).obj R))),
            e L (e (P.map (c (top s ((U q).obj R)) (u q R))) ρ) = v q M) := by
  intro X Y _ _ P U V u v R Z M
  dsimp only
  intro i ρ back hu hv hb _ ha q s A π top ht he h0 hπ
  obtain ⟨a, _, _, _, ha⟩ := ha q
  have sectionAt (j : ℕ) (hj : j ≤ s) :
      ∃ l, l ≫ top j ((U q).obj Z) = 𝟙 ((U q).obj Z) := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      obtain ⟨l, hl⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨p, hp⟩ := hπ j hj
      refine ⟨l ≫ p, ?_⟩
      rw [he j hj, Category.assoc, ← Category.assoc p, hp, Category.id_comp, hl]
  obtain ⟨l, hl⟩ := sectionAt s le_rfl
  let t := l ≫ (A s).map ((U q).map i)
  have h : t ≫ top s ((U q).obj R) ≫ u q R = u q Z ≫ i := by
    unfold t
    rw [Category.assoc, ← Category.assoc ((A s).map _), ht, Category.assoc, hu,
      ← Category.assoc l, hl, Category.id_comp]
  refine ⟨(V q).map back ≫ a ≫ P.map t, ?_⟩
  rw [Category.assoc, Category.assoc, ← Category.assoc (P.map t), ← P.map_comp, h,
    P.map_comp, Category.assoc (P.map (u q Z)),
    ← Category.assoc a, ha, ← Category.assoc ((V q).map back), hv, Category.assoc, hb,
    Category.comp_id]
