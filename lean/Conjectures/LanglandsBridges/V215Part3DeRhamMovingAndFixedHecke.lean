import Mathlib

namespace RhamHecke

private theorem readout {P Q R S : Type} (f : P → Q) (a : P → R) (b : R → P)
    (u : Q → S) (v : S → Q) (t : R ≃ S)
    (ha : Function.LeftInverse b a) (hu : Function.LeftInverse v u)
    (left : ∀ x, t (a x) = u (f x)) (right : ∀ x, f (b x) = v (t x)) :
    Function.Bijective f := by
  let g (y : Q) := b (t.symm (u y))
  have h₁ : Function.LeftInverse g f := by
    intro x
    dsimp only [g]
    rw [← left, t.symm_apply_apply, ha x]
  have h₂ : Function.RightInverse g f := by
    intro y
    dsimp only [g]
    rw [right, t.apply_symm_apply, hu y]
  exact ⟨h₁.injective, h₂.surjective⟩

end RhamHecke

open CategoryTheory

theorem Conjectures.LanglandsBridges.V215Part3DeRhamMovingAndFixedHecke : (by
  classical
  exact
    ∀ (C C₀ I J L : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} C₀]
      [CategoryTheory.HasShift C ℤ]
      (N : I → ℕ) (X Y B : I → C),
      let H := fun X Y : C => Quiver.Hom X Y
      let c := fun {X Y Z : C} (f : H X Y) (g : H Y Z) =>
        CategoryTheory.CategoryStruct.comp f g
      let Z := fun i => (CategoryTheory.shiftFunctor C (N i : ℤ)).obj (B i)
      ∀ (p : ∀ i, CategoryTheory.Iso (X i) (Y i))
        (e : ∀ i, H (Z i) (Y i))
        (U W : I → C₀) (e₀ : ∀ i, Quiver.Hom (U i) (W i))
        (G : I → CategoryTheory.Functor C₀ C)
        (left : ∀ i, CategoryTheory.Iso (Z i) ((G i).obj (U i)))
        (right : ∀ i, CategoryTheory.Iso ((G i).obj (W i)) (Y i))
        (st : L → C₀ → Type)
        (read : ∀ l, ∀ A B : C₀, Quiver.Hom A B → st l A → st l B),
        (∀ i, e i = c (left i).hom (c ((G i).map (e₀ i)) (right i).hom)) →
        (∀ A B : C₀, ∀ f : Quiver.Hom A B,
          (∀ l, Function.Bijective (read l A B f)) → CategoryTheory.IsIso f) →
        (∀ i l, ∃ (R S : Type) (a : st l (U i) → R) (b : R → st l (U i))
          (u : st l (W i) → S) (v : S → st l (W i)) (t : R ≃ S),
          Function.LeftInverse b a ∧ Function.LeftInverse v u ∧
          (∀ x, t (a x) = u (read l _ _ (e₀ i) x)) ∧
          (∀ x, read l _ _ (e₀ i) (b x) = v (t x))) →
        ∀ (src tgt : J → I)
          (x : ∀ j, H (X (src j)) (X (tgt j)))
          (y : ∀ j, H (Y (src j)) (Y (tgt j)))
          (z : ∀ j, H (Z (src j)) (Z (tgt j)))
          (units : Set I) (base : ∀ i ∈ units, H (X i) (Z i)),
          (∀ j, c (x j) (p (tgt j)).hom = c (p (src j)).hom (y j)) →
          (∀ j, c (z j) (e (tgt j)) = c (e (src j)) (y j)) →
          (∀ i, ∀ h : i ∈ units, c (base i h) (e i) = (p i).hom) →
          (∀ i, CategoryTheory.IsIso (e i)) ∧
          ∃! D : ∀ i, CategoryTheory.Iso (X i) (Z i),
            (∀ i, c (D i).hom (e i) = (p i).hom) ∧
            (∀ j, c (x j) (D (tgt j)).hom = c (D (src j)).hom (z j)) ∧
            (∀ i, ∀ h : i ∈ units, (D i).hom = base i h) ∧
            ∀ (a b t : I) (F : CategoryTheory.Functor C C)
              (r : CategoryTheory.Iso (Z a) (F.obj (X b)))
              (u : H (X a) (X t)) (v : H (F.obj (Z b)) (Z t))
              (q : H (Y a) (Y t)) (j : H (F.obj (Y b)) (Y t)),
              c (p a).hom q = c u (p t).hom →
              c (e a) q = c r.hom (c (F.map (p b).hom) j) →
              c (F.map (e b)) j = c v (e t) →
              c u (D t).hom =
                c (D a).hom (c r.hom (c (F.map (D b).hom) v))) := by
  intro C C₀ I J L _ _ _ N X Y B H c Z p e U W e₀ G left right st read fac detect test
    src tgt x y z units base hx hz hb
  dsimp only [c] at fac hx hz hb ⊢
  have iso₀ (i : I) : IsIso (e₀ i) := by
    apply detect
    intro l
    obtain ⟨R,S,a,b,u,v,t,ha,hu,comm,back⟩ := test i l
    exact RhamHecke.readout _ a b u v t ha hu comm back
  have iso (i : I) : IsIso (e i) := by
    rw [fac]
    have := iso₀ i
    infer_instance
  let D (i : I) : X i ≅ Z i := p i ≪≫ (asIso (e i)).symm
  have eq (i : I) : (D i).hom ≫ e i = (p i).hom := by
    change ((p i).hom ≫ inv (e i)) ≫ e i = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨iso, D, ⟨eq, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    apply (cancel_mono (e (tgt j))).mp
    rw [Category.assoc, eq, hx, Category.assoc, hz, ← Category.assoc, eq]
  · intro i h
    apply (cancel_mono (e i)).mp
    exact (eq i).trans (hb i h).symm
  · intro a b t F r u v q j hq hr hj
    apply (cancel_mono (e t)).mp
    calc
      (u ≫ (D t).hom) ≫ e t = u ≫ (p t).hom := by rw [Category.assoc, eq]
      _ = (p a).hom ≫ q := hq.symm
      _ = (D a).hom ≫ e a ≫ q := by rw [← Category.assoc, eq]
      _ = (D a).hom ≫ r.hom ≫ F.map (p b).hom ≫ j := by rw [hr]
      _ = (D a).hom ≫ r.hom ≫ F.map (D b).hom ≫ v ≫ e t := by
        rw [← eq b, F.map_comp, Category.assoc, hj]
      _ = ((D a).hom ≫ r.hom ≫ F.map (D b).hom ≫ v) ≫ e t := by
        simp only [Category.assoc]
  · intro D' h
    funext i
    apply Iso.ext
    apply (cancel_mono (e i)).mp
    exact (h.1 i).trans (eq i).symm
