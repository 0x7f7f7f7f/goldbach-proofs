import Mathlib

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

private theorem smallNonzeroAbelian :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C), ∃ X : C, 𝟙 X ≠ 0 := by
  let C := SmallModel.{0} (FGModuleCat.{0} ℚ)
  let e : FGModuleCat.{0} ℚ ≌ C := equivSmallModel _
  let : Preadditive C := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let : HasFiniteProducts C := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let : Abelian C := abelianOfEquivalence e.inverse
  let X := FGModuleCat.of ℚ ℚ
  refine ⟨C, inferInstance, inferInstance, e.functor.obj X, ?_⟩
  intro h
  have he : 𝟙 X = 0 := by
    apply e.functor.map_injective
    rw [CategoryTheory.Functor.map_id, e.functor.map_zero, h]
  have : (1 : ℚ) = 0 := ConcreteCategory.congr_hom he (1 : ℚ)
  exact one_ne_zero this

theorem Conjectures.Cuts.Refute63e118f569af6e3cc64d8928 : ¬ (by
  classical
  exact
    ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Abelian C],
      let H : C → C → Type := fun a b => Quiver.Hom a b
      let c : {x y z : C} → H x y → H y z → H x z :=
        fun {x y z} f g => CategoryTheory.CategoryStruct.comp f g
      let mono := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Z X), (c g f = c h f → g = h)
      let epi := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Y Z), (c f g = c f h → g = h)
      ∀ (L O Q P P' : ℤ → C) (a : ∀ j, H (L j) (O j))
        (f : ∀ j, H (O j) (Q j)) (b : ∀ j, H (Q j) (L (j+1)))
        (p : ∀ j, H (O (j+1)) (P j)) (i : ∀ j, H (P j) (O j))
        (p' : ∀ j, H (Q (j+1)) (P' j)) (i' : ∀ j, H (P' j) (Q j)),
        (∀ j, epi (p j) ∧ mono (i j) ∧ epi (p' j) ∧ mono (i' j)) →
        (∀ j, c (c (p j) (i j)) (f j) = c (f (j+1)) (c (p' j) (i' j))) →
        ∃ u : ∀ j, H (P j) (P' j),
          (∀ j, c (p j) (u j) = c (f (j+1)) (p' j) ∧
            c (u j) (i' j) = c (i j) (f j)) ∧
          (∀ v : ∀ j, H (P j) (P' j),
            ((∀ j, c (p j) (v j) = c (f (j+1)) (p' j)) → v = u)) ∧
          ∀ (w : C → ℕ) (r : ∀ X Y : C, H X Y → ℕ),
            (∀ X Y (g : H X Y), r X Y g ≤ w X ∧ r X Y g ≤ w Y ∧
              (epi g → r X Y g = w Y) ∧ (mono g → r X Y g = w X)) →
            (∀ X Y Z (g : H X Y) (h : H Y Z),
              r X Y g + r Y Z h ≤ w Y + r X Z (c g h)) →
            (∀ j, w (L j) = 0 ∧
              r _ _ (a j) + r _ _ (f j) = w (O j) ∧
              r _ _ (f j) + r _ _ (b j) = w (Q j)) →
            (∀ j, r _ _ (f j) = w (O j) ∧ r _ _ (f j) = w (Q j) ∧
              r _ _ (u j) = w (P j) ∧ r _ _ (u j) = w (P' j) ∧
              r _ _ (c (p j) (i j)) = r _ _ (c (p' j) (i' j)) ∧
              r _ _ (c (p j) (i j)) = w (P j)) ∧
            ∀ (g a₀ deg : ℕ) (t : ℤ → ℕ),
              let m := 54 * (g-1) + deg
              (∀ h : ℤ, 27^a₀ * t h ≤ r _ _ (c (p' (m+h)) (i' (m+h)))) →
              ∀ h : ℤ, 27^a₀ * t h ≤ w (P (m+h)) ∧
                27^a₀ * t h ≤ r _ _ (c (p (m+h)) (i (m+h)))) := by
  classical
  intro claim
  obtain ⟨C, cC, aC, X, hX⟩ := smallNonzeroAbelian
  let w (A : C) : ℕ := if 𝟙 A = 0 then 0 else 1
  let r (A B : C) (_ : A ⟶ B) : ℕ := min (w A) (w B)
  have hx : w X = 1 := ite_eq_right hX
  have hz : w 0 = 0 := ite_eq_left ((isZero_zero C).eq_of_src _ _)
  specialize claim C
  dsimp only at claim
  specialize claim (fun _ => 0) (fun _ => X) (fun _ => X) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 𝟙 X) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)
  have base : ∀ (Z : C) (g h : (0 : C) ⟶ Z), (0 : X ⟶ 0) ≫ g = 0 ≫ h → g = h :=
    fun _ g h _ => (isZero_zero C).eq_of_src g h
  have dual : ∀ (Z : C) (g h : Z ⟶ (0 : C)), g ≫ (0 : 0 ⟶ X) = h ≫ 0 → g = h :=
    fun _ g h _ => (isZero_zero C).eq_of_tgt g h
  obtain ⟨u, _, _, hh⟩ := claim (fun _ => ⟨base, dual, base, dual⟩) (by intro j; simp)
  specialize hh w r
  have h := hh (by
      intro A B f
      refine ⟨min_le_left _ _, min_le_right _ _, ?_, ?_⟩
      · intro he
        apply min_eq_right
        by_cases ha : 𝟙 A = 0
        · have hf : f = 0 := by simpa using congrArg (fun m : A ⟶ A => m ≫ f) ha
          have hb : 𝟙 B = 0 := he B _ _ (by simp [hf])
          simp [w, hb]
        · simp [w, ha]
          split <;> omega
      · intro hm
        apply min_eq_left
        by_cases hb : 𝟙 B = 0
        · have hf : f = 0 := by simpa using congrArg (fun m : B ⟶ B => f ≫ m) hb
          have ha : 𝟙 A = 0 := hm A _ _ (by simp [hf])
          simp [w, ha]
        · simp [w, hb]
          split <;> omega)
    (by intro A B D f g; unfold r; omega)
    (by intro j; simp [r, hz, hx])
  have bad := (h.1 0).2.2.2.2.2
  simp [r, hz, hx] at bad
