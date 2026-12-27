import Mathlib
/- EDGE II, line 198. Domains of modifications under Frobenius. -/
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable (k : Type) [Field k] [Fintype k] (A : Type) [CommRing A] [Algebra k A]

abbrev base := Spec (CommRingCat.of k)
abbrev affine := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

def arithmetic : affine k A ⟶ affine k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k A).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (FiniteField.frobeniusAlgHom k A).commutes x)

variable (n : ℕ)
abbrev family (_ : Fin n) := affine k A
abbrev legs := ∏ᶜ (family k A n)

def proj (i : Fin n) : legs k A n ⟶ affine k A := Pi.π (family k A n) i

def rotate (I : Finset (Fin n)) : legs k A n ⟶ legs k A n :=
  Pi.lift fun i => proj k A n i ≫ (if i ∈ I then arithmetic k A else 𝟙 _)

theorem rotate_proj (I : Finset (Fin n)) (i : Fin n) :
    rotate k A n I ≫ proj k A n i = proj k A n i ≫
      (if i ∈ I then arithmetic k A else 𝟙 _) := by
  unfold rotate proj
  rw [Pi.lift_comp_π]


omit [Fintype k] in
theorem legs_ext {Z : Over (base k)} {f g : Z ⟶ legs k A n}
    (h : ∀ i, f ≫ proj k A n i = g ≫ proj k A n i) : f = g :=
  Pi.hom_ext _ _ h

theorem commute (I J : Finset (Fin n)) :
    rotate k A n I ≫ rotate k A n J = rotate k A n J ≫ rotate k A n I := by
  apply legs_ext
  intro i
  rw [Category.assoc,Category.assoc,rotate_proj,rotate_proj,← Category.assoc,← Category.assoc,
    rotate_proj,rotate_proj]
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [hi,hj]

theorem combine {I J : Finset (Fin n)} (h : Disjoint I J) :
    rotate k A n I ≫ rotate k A n J = rotate k A n (I ∪ J) := by
  apply legs_ext
  intro i
  rw [Category.assoc,rotate_proj,← Category.assoc,rotate_proj,rotate_proj]
  by_cases hi : i ∈ I
  · have hj := Finset.disjoint_left.mp h hi
    simp [hi,hj]
  · simp [hi]

def merge {m : ℕ} (u : Fin n → Fin m) : legs k A m ⟶ legs k A n :=
  Pi.lift fun i => proj k A m (u i)

omit [Fintype k] in
theorem merge_proj {m : ℕ} (u : Fin n → Fin m) (i : Fin n) :
    merge k A n u ≫ proj k A n i = proj k A m (u i) := by
  unfold merge proj
  rw [Pi.lift_comp_π]

theorem merge_rotate {m : ℕ} (u : Fin n → Fin m) (J : Finset (Fin m)) :
    rotate k A m J ≫ merge k A n u =
      merge k A n u ≫ rotate k A n (Finset.univ.filter fun i => u i ∈ J) := by
  apply legs_ext
  intro i
  rw [Category.assoc,merge_proj,rotate_proj,Category.assoc,rotate_proj,← Category.assoc,merge_proj]
  simp

def diagonal : affine k A ⟶ legs k A n := Pi.lift fun _ => 𝟙 (affine k A)

theorem diagonal_all :
    diagonal k A n ≫ rotate k A n Finset.univ = arithmetic k A ≫ diagonal k A n := by
  apply legs_ext
  intro i
  rw [Category.assoc,rotate_proj]
  simp [diagonal,proj]





end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {k : Type} [Field k] {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]

def specOver (f : A →ₐ[k] B) : affine k B ⟶ affine k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact f.commutes x)

theorem spec_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    specOver g ≫ specOver f = specOver (g.comp f) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

variable {n : ℕ}
def tuple (f : Fin n → A →ₐ[k] B) : affine k B ⟶ legs k A n :=
  Pi.lift fun i => specOver (f i)

theorem tuple_proj (f : Fin n → A →ₐ[k] B) (i : Fin n) :
    tuple f ≫ proj k A n i = specOver (f i) := by
  unfold tuple proj
  rw [Pi.lift_comp_π]

theorem tuple_comp (f : Fin n → A →ₐ[k] B) (g : B →ₐ[k] C) :
    specOver g ≫ tuple f = tuple (fun i => g.comp (f i)) := by
  apply legs_ext
  intro i
  rw [Category.assoc,tuple_proj,tuple_proj,spec_comp]

variable [Fintype k]
def move (I : Finset (Fin n)) (f : Fin n → A →ₐ[k] B) (i : Fin n) : A →ₐ[k] B :=
  if i ∈ I then (FiniteField.frobeniusAlgHom k B).comp (f i) else f i

theorem tuple_rotate (f : Fin n → A →ₐ[k] B) (I : Finset (Fin n)) :
    tuple f ≫ rotate k A n I = tuple (move I f) := by
  apply legs_ext
  intro i
  rw [Category.assoc,rotate_proj,← Category.assoc,tuple_proj,tuple_proj]
  by_cases h : i ∈ I
  · rw [ite_eq_left h,show arithmetic k A = specOver (FiniteField.frobeniusAlgHom k A) from rfl,
      spec_comp]
    apply congrArg specOver
    ext a
    simp [move,h]
  · simp [move,h]

theorem tuple_total (f : Fin n → A →ₐ[k] B) :
    tuple f ≫ rotate k A n Finset.univ = arithmetic k B ≫ tuple f := by
  rw [tuple_rotate,show arithmetic k B = specOver (FiniteField.frobeniusAlgHom k B) from rfl,
    tuple_comp]
  apply congrArg tuple
  funext i
  simp [move]



end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {Z T : Over X}

structure Window (Z : Over X) where
  contains : ∀ {Y : Over X}, (Y ⟶ Z) → Prop
  down : ∀ {Y W : Over X} {y : Y ⟶ Z} (u : W ⟶ Y), contains y → contains (u ≫ y)

def Window.all (Z : Over X) : Window Z := ⟨fun _ => True,fun _ _ => trivial⟩

def Window.meet (U V : Window Z) : Window Z where
  contains y := U.contains y ∧ V.contains y
  down u h := ⟨U.down u h.1,V.down u h.2⟩

def Window.pull (U : Window Z) (f : T ⟶ Z) : Window T where
  contains y := U.contains (y ≫ f)
  down u h := by rw [Category.assoc]; exact U.down u h

end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LegGeometry
variable {k : Type} [Field k] [Fintype k] (X : Over (base k))
  (A : Type) [CommRing A] [Algebra k A]

abbrev family : Over X.left := Over.mk (pullback.fst X.hom (affine k A).hom)
abbrev parameter : (family X A).left ⟶ (affine k A).left :=
  pullback.snd X.hom (affine k A).hom

def frobenius : family X A ⟶ family X A :=
  Over.homMk (pullback.lift (family X A).hom (parameter X A ≫ (arithmetic k A).left)
    (by
      rw [Category.assoc,Over.w]
      exact pullback.condition)) (pullback.lift_fst _ _ _)

theorem frobenius_parameter :
    (frobenius X A).left ≫ parameter X A = parameter X A ≫ (arithmetic k A).left :=
  pullback.lift_snd _ _ _

variable {A X} {n : ℕ}
abbrev Positions (X : Over (base k)) (A : Type) [CommRing A] [Algebra k A] (n : ℕ) :=
  Fin n → (affine k A ⟶ X)

/-- Test maps disjoint from the graphs of a block of legs.
A nonempty test scheme mapping to the intersection detects failure. -/
def away (x : Positions X A n) (I : Finset (Fin n)) : Window (family X A) where
  contains {Y} y := ∀ i ∈ I, ∀ (T : Scheme.{0}) (_ : Nonempty T) (t : T ⟶ Y.left),
    t ≫ Y.hom ≠ t ≫ y.left ≫ parameter X A ≫ (x i).left
  down {Y W y} u h := by
    intro i hi T ht t eq
    apply h i hi T ht (t ≫ u.left)
    rw [Category.assoc,Over.w,Category.assoc,eq]
    rfl

def shift (x : Positions X A n) (I : Finset (Fin n)) : Positions X A n :=
  fun i => if i ∈ I then arithmetic k A ≫ x i else x i

theorem Window.ext {B : Scheme.{0}} {Z : Over B} {U V : Window Z}
    (h : ∀ (Y : Over B) (y : Y ⟶ Z), U.contains y ↔ V.contains y) : U = V := by
  cases U
  cases V
  congr
  funext Y y
  exact propext (h Y y)

theorem away_pull (x : Positions X A n) (I : Finset (Fin n)) :
    (away x I).pull (frobenius X A) = away (shift x I) I := by
  apply Window.ext
  intro Y y
  change (∀ i ∈ I, ∀ (T : Scheme.{0}) (_ : Nonempty T) (t : T ⟶ Y.left),
    t ≫ Y.hom ≠ t ≫ (y.left ≫ (frobenius X A).left) ≫ parameter X A ≫ (x i).left) ↔ _
  simp only [away,shift,Category.assoc]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [ite_eq_left hi]
  simp only [Over.comp_left,← Category.assoc (frobenius X A).left,
    frobenius_parameter,Category.assoc (parameter X A)]


end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
open ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
theorem Conjectures.GeneralizedRamanujan.FrobeniusGraphSupport :
  (by
  classical
  exact ∀ (k : Type) [Field k] [Fintype k] (X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (A : Type) [CommRing A] [Algebra k A], let S := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k A))); let Z := CategoryTheory.Over.mk (CategoryTheory.Limits.pullback.fst X.hom S.hom); let p := CategoryTheory.Limits.pullback.snd X.hom S.hom; let F := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k A).toRingHom); ∃! σ : Quiver.Hom Z Z, CategoryTheory.CategoryStruct.comp σ.left p = CategoryTheory.CategoryStruct.comp p F ∧ ∀ (n : ℕ) (x : Fin n → Quiver.Hom S X) (I : Finset (Fin n)) (Y : CategoryTheory.Over X.left) (y : Quiver.Hom Y Z), let misses := fun (z : Quiver.Hom Y Z) (u : Fin n → Quiver.Hom S.left X.left) => ∀ i ∈ I, ∀ (T : AlgebraicGeometry.Scheme.{0}) (_ : Nonempty T) (t : Quiver.Hom T Y.left), CategoryTheory.CategoryStruct.comp t Y.hom ≠ CategoryTheory.CategoryStruct.comp t (CategoryTheory.CategoryStruct.comp z.left (CategoryTheory.CategoryStruct.comp p (u i))); (misses (CategoryTheory.CategoryStruct.comp y σ) (fun i => (x i).left) ↔ misses y (fun i => if i ∈ I then CategoryTheory.CategoryStruct.comp F (x i).left else (x i).left))) := by
  classical
  intro k _ _ X A _ _
  refine ⟨frobenius X A, ⟨frobenius_parameter X A, ?_⟩, ?_⟩
  · intro n x I Y y
    refine Iff.trans (congrArg (fun U : Window (family X A) => U.contains y) (away_pull x I)).to_iff ?_
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp only [shift,ite_eq_left hi,CategoryTheory.Over.comp_left]
    rfl
  · intro σ h
    apply CategoryTheory.Over.OverMorphism.ext
    apply CategoryTheory.Limits.pullback.hom_ext
    · exact (CategoryTheory.Over.w σ).trans (CategoryTheory.Over.w (frobenius X A)).symm
    · exact h.1.trans (frobenius_parameter X A).symm
