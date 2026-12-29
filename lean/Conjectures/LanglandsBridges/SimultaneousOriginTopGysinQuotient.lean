import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem Conjectures.LanglandsBridges.SimultaneousOriginTopGysinQuotient : (by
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
      let iso := fun {X Y : C} (f : H X Y) =>
        ∃ g : H Y X, c f g = CategoryTheory.CategoryStruct.id X ∧
          c g f = CategoryTheory.CategoryStruct.id Y
      let van := fun X : C => CategoryTheory.CategoryStruct.id X = (0 : H X X)
      let ex := fun {X Y Z : C} (f : H X Y) (g : H Y Z) =>
        c f g = 0 ∧ ∀ (U : C) (v : H U Y), (c v g = 0 →
          ∃ V : C, ∃ (r : H V U) (u : H V X), epi r ∧ c r v = c u f)
      ∀ (M Q J : ℕ → C)
        (l : ∀ i, H (M i) (M (i+2))) (p : ∀ i, H (M (i+2)) (Q i))
        (t : ∀ i, H (Q i) (M (i+1))) (a : ∀ i, H (J i) (Q (i+1)))
        (P : C) (s : H (Q 1) P) (e : H P (Q 0)),
        (∀ i, ex (l i) (p i) ∧ ex (p i) (t i) ∧ ex (t i) (l (i+1))) →
        (∃ b : ℕ, ∀ i, (b ≤ i → van (M i))) →
        (∀ i, iso (a i)) →
        (∀ (i : ℕ) (Z : C) (u : H (J (i+1)) Z), u = 0) →
        epi s → mono e → c s e = c (t 1) (p 0) →
        (∀ i, van (Q (i+2))) ∧ (∀ i, van (M (i+3))) ∧ iso (t 1) ∧
        (∃ q : H (M 2) P, c (t 1) q = s ∧ c q e = p 0 ∧ epi q ∧
          c (l 0) q = 0 ∧
          ∀ (Z : C) (v : H (M 2) Z), (c (l 0) v = 0 → ∃! w : H P Z, c q w = v))) := by
  intro C _ _ H c mono epi iso van ex M Q J l p t a P s e hex htop ha hJ hs he hse
  have out {A B : C} (h : van A) (f : A ⟶ B) : f = 0 := by
    change 𝟙 A = 0 at h
    rw [← Category.id_comp f, h, zero_comp]
  have into {A B : C} (h : van B) (f : A ⟶ B) : f = 0 := by
    change 𝟙 B = 0 at h
    rw [← Category.comp_id f, h, comp_zero]
  have kill {A B D U Z : C} {f : A ⟶ B} {g : B ⟶ D} (h : ex f g)
      (v : U ⟶ B) (w : B ⟶ Z) (hv : v ≫ g = 0) (hw : f ≫ w = 0) : v ≫ w = 0 := by
    obtain ⟨V, r, u, hr, hu⟩ := h.2 U v hv
    change r ≫ v = u ≫ f at hu
    apply hr Z
    change r ≫ v ≫ w = r ≫ 0
    rw [← Category.assoc, hu, Category.assoc, hw, comp_zero, comp_zero]
  have hQ (i : ℕ) : van (Q (i+2)) := by
    obtain ⟨g, _, hg⟩ := ha (i+1)
    change g ≫ a (i+1) = 𝟙 (Q (i+2)) at hg
    change 𝟙 (Q (i+2)) = 0
    rw [← hg, hJ i _ (a (i+1)), comp_zero]
  obtain ⟨b, hb⟩ := htop
  have down (k i : ℕ) (hi : b ≤ i+3+2*k) : van (M (i+3)) := by
    induction k generalizing i with
    | zero => exact hb _ (by omega)
    | succ k ih =>
      have hv : van (M (i+5)) := ih (i+2) (by omega)
      have hh := kill (hex (i+2)).2.2 (𝟙 _) (𝟙 _)
        (into hv _) (out (hQ i) _)
      rw [Category.id_comp] at hh
      exact hh
  have hM (i : ℕ) : van (M (i+3)) := down b i (by omega)
  have tm : Mono (t 1) := by
    apply Preadditive.mono_of_cancel_zero
    intro U v hv
    have hh := kill (hex 1).2.1 v (𝟙 _) hv (out (hM 0) _)
    rwa [Category.comp_id] at hh
  have te : Epi (t 1) := by
    apply Preadditive.epi_of_cancel_zero
    intro U w hw
    have hh := kill (hex 1).2.2 (𝟙 _) w (into (hM 1) _) hw
    rwa [Category.id_comp] at hh
  have ti : IsIso (t 1) := isIso_of_mono_of_epi _
  refine ⟨hQ, hM, ⟨inv (t 1), IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩, ?_⟩
  let q : M 2 ⟶ P := inv (t 1) ≫ s
  have tq : t 1 ≫ q = s := by simp [q]
  have qe : q ≫ e = p 0 := by
    apply (cancel_epi (t 1)).mp
    rw [← Category.assoc, tq]
    exact hse
  have es : Epi s := ⟨fun {Z} => hs Z⟩
  have eq : Epi q := by unfold q; infer_instance
  have lq : l 0 ≫ q = 0 := by
    apply he
    change (l 0 ≫ q) ≫ e = 0 ≫ e
    rw [Category.assoc, qe, zero_comp]
    exact (hex 0).1.1
  refine ⟨q, tq, qe, fun Z _ _ => (cancel_epi q).mp, lq, ?_⟩
  intro Z v hv
  have hp : kernel.ι q ≫ p 0 = 0 := by
    rw [← qe, ← Category.assoc, kernel.condition, zero_comp]
  have hk := kill (hex 0).1 (kernel.ι q) v hp hv
  refine ⟨Abelian.epiDesc q v hk, Abelian.comp_epiDesc q v hk, ?_⟩
  intro w hw
  exact (cancel_epi q).mp (hw.trans (Abelian.comp_epiDesc q v hk).symm)
