import Mathlib
import Conjectures.GeneralizedRamanujan.EtaleLegDescent


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ResearchSupport.Defs.Ramanujan.C3.LegGeometry
open ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka

private theorem avoidTest {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]
    {X : Over (base k)} {n : ℕ} (N : Over X.left) (x : Positions X A n) :
    (∀ {Y : Over X.left} (y : Y ⟶ ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.family X A),
      Nonempty (Y ⟶ N) → (away x Finset.univ).contains y) ↔
    ∀ (i : Fin n) (T : Scheme.{0}), Nonempty T → ∀ (r : T ⟶ (affine k A).left)
      (s : T ⟶ N.left), s ≫ N.hom ≠ r ≫ (x i).left := by
  constructor
  · intro h i T ht r s e
    let Y := Over.mk (s ≫ N.hom)
    have c : (s ≫ N.hom) ≫ X.hom = r ≫ (affine k A).hom := by
      rw [e,Category.assoc,Over.w]
    let y : Y ⟶ ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.family X A :=
      Over.homMk (pullback.lift _ _ c) (pullback.lift_fst _ _ c)
    apply h y ⟨Over.homMk s rfl⟩ i (Finset.mem_univ _) T ht (𝟙 T)
    change 𝟙 T ≫ s ≫ N.hom = 𝟙 T ≫ pullback.lift _ _ c ≫ pullback.snd _ _ ≫ (x i).left
    rw [pullback.lift_snd_assoc,e]
  · rintro h Y y ⟨g⟩ i _ T ht t e
    apply h i T ht (t ≫ y.left ≫ parameter X A) (t ≫ g.left)
    rw [Category.assoc, Over.w, Category.assoc, Category.assoc]
    exact e


theorem Conjectures.GeneralizedRamanujan.LevelAvoidanceDescent : (by
  classical
  exact ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] (J : Type) (B : J → CommAlgCat.{0} k) (f : ∀ i, A →ₐ[k] B i) (X : CategoryTheory.Over (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.base k)) (n : ℕ), CategoryTheory.Presieve.ofArrows (fun i => (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.affine k (B i)).left) (fun i => (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.specOver (f i)).left) ∈ AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.affine k A).left → ∀ (N : CategoryTheory.Over X.left) (x : ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Positions X A n), ((∀ {Y : CategoryTheory.Over X.left} (y : Quiver.Hom Y (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.family X A)), Nonempty (Quiver.Hom Y N) → (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.away x Finset.univ).contains y) ↔ ∀ i, (∀ {Y : CategoryTheory.Over X.left} (y : Quiver.Hom Y (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.family X (B i))), Nonempty (Quiver.Hom Y N) → (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.away (fun a => CategoryTheory.CategoryStruct.comp (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.specOver (f i)) (x a)) Finset.univ).contains y))) := by
  classical
  intro k _ A _ _ J B f X n hp N x
  rw [avoidTest N x]
  constructor
  · intro h j
    apply (avoidTest N (fun a => specOver (f j) ≫ x a)).mpr
    intro i T ht r s e
    apply h i T ht (r ≫ (specOver (f j)).left) s
    rw [Category.assoc]
    exact e
  · intro h i T ht r s e
    obtain ⟨t⟩ := ht
    obtain ⟨j,u,hu⟩ := ((Scheme.ofArrows_mem_precoverage_iff @Etale).mp hp).1 (r t)
    let g := (specOver (f j)).left
    obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := g) t u hu.symm
    have a := (avoidTest N (fun a => specOver (f j) ≫ x a)).mp (h j)
    apply a i (pullback r g) ⟨z⟩ (pullback.snd r g) (pullback.fst r g ≫ s)
    change (pullback.fst r g ≫ s) ≫ N.hom = pullback.snd r g ≫ g ≫ (x i).left
    rw [Category.assoc,e,pullback.condition_assoc]
