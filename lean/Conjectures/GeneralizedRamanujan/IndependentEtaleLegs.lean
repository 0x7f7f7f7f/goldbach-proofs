import Conjectures.GeneralizedRamanujan.EtaleStalkAction
/- EDGE II line 142, geometric fibers, and IV C3. -/
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  (Φ : GrothendieckTopology.Point.{0} J) (n : ℕ)

abbrev Lifts := Fin n → Φ.fiber.Elements

theorem small_lifts : InitiallySmall.{0} (Lifts Φ n) := by
  obtain ⟨s,hs,h⟩ := (initiallySmall_iff_exists_small_weakly_initial_set Φ.fiber.Elements).mp
    Φ.initiallySmall
  let r : (Fin n → s) → Lifts Φ n := fun y i => (y i).val
  apply (initiallySmall_iff_exists_small_weakly_initial_set (Lifts Φ n)).mpr
  refine ⟨Set.range r, inferInstance, ?_⟩
  intro x
  choose y hy f using fun i => h (x i)
  exact ⟨_,⟨fun i => ⟨y i,hy i⟩,rfl⟩,⟨fun i => (f i).some⟩⟩

def forgetLifts : Lifts Φ n ⥤ (Fin n → C) where
  obj x i := (x i).1
  map f i := (f i).1
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R : Type} [CommRing R] (P : (Fin n → C)ᵒᵖ ⥤ ModuleCat.{0} R)

instance : HasColimitsOfShape (Lifts Φ n)ᵒᵖ (ModuleCat.{0} R) := by
  let := small_lifts Φ n
  exact hasColimitsOfShape_of_finallySmall _ _

abbrev productFiber := colimit ((forgetLifts Φ n).op ⋙ P)
abbrev germ (x : Lifts Φ n) : P.obj (op ((forgetLifts Φ n).obj x)) ⟶ productFiber Φ n P :=
  colimit.ι ((forgetLifts Φ n).op ⋙ P) (op x)


def changeLifts (a : Fin n → (Φ.fiber ⟶ Φ.fiber)) : Lifts Φ n ⥤ Lifts Φ n where
  obj x i := (a i).mapElements.obj (x i)
  map f i := (a i).mapElements.map (f i)
  map_id x := funext fun i => (a i).mapElements.map_id (x i)
  map_comp f g := funext fun i => (a i).mapElements.map_comp (f i) (g i)

def onProduct (a : Fin n → (Φ.fiber ⟶ Φ.fiber)) :
    productFiber Φ n P ⟶ productFiber Φ n P :=
  colimit.pre ((forgetLifts Φ n).op ⋙ P) (changeLifts Φ n a).op

theorem on_germ (a : Fin n → (Φ.fiber ⟶ Φ.fiber)) (x : Lifts Φ n) :
    germ Φ n P x ≫ onProduct Φ n P a = germ Φ n P ((changeLifts Φ n a).obj x) :=
  colimit.ι_pre ((forgetLifts Φ n).op ⋙ P) (changeLifts Φ n a).op (op x)

theorem product_ext {M : ModuleCat.{0} R} {f g : productFiber Φ n P ⟶ M}
    (h : ∀ x, germ Φ n P x ≫ f = germ Φ n P x ≫ g) : f = g :=
  colimit.hom_ext fun x => h x.unop

theorem on_one : onProduct Φ n P (fun _ => 𝟙 _) = 𝟙 _ := by
  apply product_ext
  intro x
  rw [on_germ,Category.comp_id]
  rfl

theorem on_comp (a b : Fin n → (Φ.fiber ⟶ Φ.fiber)) :
    onProduct Φ n P (fun i => a i ≫ b i) = onProduct Φ n P a ≫ onProduct Φ n P b := by
  apply product_ext
  intro x
  rw [on_germ,← Category.assoc,on_germ]
  exact (on_germ Φ n P b ((changeLifts Φ n a).obj x)).symm



end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (n : ℕ) (P : (Fin n → S.Etale)ᵒᵖ ⥤ ModuleCat.{0} R)

abbrev point := Scheme.pointSmallEtale (geometric s)
abbrev independent := productFiber (point s) n P
def moves (g : Fin n → absoluteGaloisGroup F) (i : Fin n) :=
  movePoint (geometric s) (galoisPoint s (g i))

def actions : (Fin n → absoluteGaloisGroup F) →* End (independent s n P) where
  toFun g := End.of (onProduct (point s) n P (moves s n g))
  map_one' := by
    have h : moves s n 1 = fun _ => 𝟙 _ := by
      funext i
      simp [moves,move_one]
    rw [h,on_one]
    rfl
  map_mul' g h := by
    have e : moves s n (g*h) = fun i => moves s n h i ≫ moves s n g i := by
      funext i
      simp [moves,move_mul]
    rw [e,on_comp]
    rfl

def independentRep : Representation R (Fin n → absoluteGaloisGroup F) (independent s n P) :=
  (ModuleCat.endRingEquiv (independent s n P)).toMonoidHom.comp (actions s n P)

theorem independent_germ (g : Fin n → absoluteGaloisGroup F) (x : Lifts (point s) n)
    (v : P.obj (op ((forgetLifts (point s) n).obj x))) :
    independentRep s n P g ((germ (point s) n P x).hom v) =
      (germ (point s) n P ((changeLifts (point s) n (moves s n g)).obj x)).hom v :=
  ConcreteCategory.congr_hom (on_germ (point s) n P (moves s n g) x) v


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport

def repeatObj (C : Type 1) [Category.{0} C] (n : ℕ) : C ⥤ (Fin n → C) where
  obj x _ := x
  map f _ := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance repeat_initial (C : Type 1) [Category.{0} C] [IsCofiltered C] (n : ℕ) :
    (repeatObj C n).Initial := by
  classical
  apply Functor.initial_of_exists_of_isCofiltered
  · intro d
    obtain ⟨x,h⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image d)
    exact ⟨x,⟨fun i => (h (Finset.mem_image_of_mem d (Finset.mem_univ i))).some⟩⟩
  · intro d c f g
    choose z a ha using fun i => IsCofilteredOrEmpty.cone_maps (f i) (g i)
    obtain ⟨x,b,t,h⟩ := IsCofiltered.wideCospan (j := z) (i := c) a
    refine ⟨x,b,?_⟩
    funext i
    change b ≫ f i = b ≫ g i
    rw [← h i]
    exact (Category.assoc (t i) (a i) (f i)).trans
      ((congrArg (fun u => t i ≫ u) (ha i)).trans (Category.assoc (t i) (a i) (g i)).symm)

variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (n : ℕ) (P : (Fin n → S.Etale)ᵒᵖ ⥤ ModuleCat.{0} R)

abbrev alongDiagonal := (repeatObj S.Etale n).op ⋙ P

def identify : (point s).presheafFiber.obj (alongDiagonal n P) ≅ independent s n P :=
  Functor.Final.colimitIso (repeatObj (point s).fiber.Elements n).op
    ((forgetLifts (point s) n).op ⋙ P)

theorem identify_germ (X : S.Etale) (x : (point s).fiber.obj X) :
    (point s).toPresheafFiber X x (alongDiagonal n P) ≫ (identify s n P).hom =
      germ (point s) n P (fun _ => (point s).fiber.elementsMk X x) :=
  colimit.ι_pre ((forgetLifts (point s) n).op ⋙ P)
    (repeatObj (point s).fiber.Elements n).op (op ((point s).fiber.elementsMk X x))

theorem identify_action (g : absoluteGaloisGroup F) :
    (galoisStalk s (alongDiagonal n P) g).asHom ≫ (identify s n P).hom =
      (identify s n P).hom ≫ (actions s n P (fun _ => g)).asHom := by
  apply (point s).presheafFiber_hom_ext
  intro X x
  rw [← Category.assoc,← Category.assoc,identify_germ]
  change ((point s).toPresheafFiber X x (alongDiagonal n P) ≫
      onStalk (point s) (alongDiagonal n P) (movePoint (geometric s) (galoisPoint s g))) ≫
        (identify s n P).hom = _
  rw [germ_action,identify_germ]
  exact (on_germ (point s) n P (moves s n fun _ => g)
    (fun _ => (point s).fiber.elementsMk X x)).symm


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {n : ℕ} {C : Type 1} [Category.{0} C] [HasProductsOfShape (Fin n) C]
  {X Y Z : Fin n → C}

theorem map_product_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    Limits.Pi.map f ≫ Limits.Pi.map g = Limits.Pi.map (fun i => f i ≫ g i) := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc,Limits.Pi.map_π,Limits.Pi.map_π_assoc]

theorem slot_pullback (f : ∀ i, X i ⟶ Y i) (i : Fin n) (e : ∀ j, j ≠ i → IsIso (f j)) :
    IsPullback (Pi.π X i) (Limits.Pi.map f) (f i) (Pi.π Y i) := by
  apply IsPullback.mk' (Limits.Pi.map_π f i).symm
  · intro T a b h h'
    apply Pi.hom_ext
    intro j
    by_cases eq : j = i
    · subst j
      exact h
    · let := e j eq
      apply (cancel_mono (f j)).mp
      rw [Category.assoc,Category.assoc,← Limits.Pi.map_π,← Category.assoc,← Category.assoc,h']
  · intro T a b h
    have aux : ∀ j, ∃ l : T ⟶ X j, l ≫ f j = b ≫ Pi.π Y j ∧
        ∀ eq : j = i, l ≫ eqToHom (congrArg X eq) = a := by
      intro j
      by_cases eq : j = i
      · subst j
        exact ⟨a,h,fun _ => by simp⟩
      · let := e j eq
        exact ⟨b ≫ Pi.π Y j ≫ inv (f j),by simp,fun h => (eq h).elim⟩
    choose l hl using aux
    refine ⟨Pi.lift l,?_,?_⟩
    · rw [Pi.lift_comp_π]
      simpa using (hl i).2 rfl
    · apply Pi.hom_ext
      intro j
      rw [Category.assoc,Limits.Pi.map_π,← Category.assoc,Pi.lift_comp_π,(hl j).1]


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {n : ℕ} {B : Scheme.{0}} {X Y : Fin n → Over B}

theorem etale_product (f : ∀ i, X i ⟶ Y i) (h : ∀ i, Etale (f i).left) :
    Etale (Limits.Pi.map f).left := by
  suffices ∀ I : Finset (Fin n), ∀ (U : Fin n → Over B) (g : ∀ i, U i ⟶ Y i),
      (∀ i, Etale (g i).left) → (∀ i, i ∉ I → IsIso (g i)) →
        Etale (Limits.Pi.map g).left from this Finset.univ X f h (by simp)
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro U g _ e
    have iso : ∀ i, IsIso (g i) := fun i => e i (by simp)
    let E := Limits.Pi.mapIso (fun i => asIso (g i))
    change Etale ((Over.forget B).map E.hom)
    infer_instance
  | @insert i I hi ih =>
    intro U g hg e
    have split : ∀ j, ∃ (V : Over B) (a : U j ⟶ V) (b : V ⟶ Y j),
        a ≫ b = g j ∧ Etale a.left ∧ Etale b.left ∧
        (j ≠ i → IsIso a) ∧ (j ∉ I → IsIso b) := by
      intro j
      by_cases hj : j = i
      · exact ⟨Y j,g j,𝟙 _,by simp,hg j,by change Etale (𝟙 (Y j).left); infer_instance,
          fun k => (k hj).elim,fun _ => inferInstance⟩
      · exact ⟨U j,𝟙 _,g j,by simp,by change Etale (𝟙 (U j).left); infer_instance,hg j,
          fun _ => inferInstance,fun h' => e j (by simp [hj,h'])⟩
    choose V a b H using split
    have pb := (slot_pullback a i (fun j => (H j).2.2.2.1)).map (Over.forget B)
    have ha : Etale (Limits.Pi.map a).left :=
      MorphismProperty.of_isPullback (P := @Etale) pb (H i).2.1
    have hb := ih V b (fun j => (H j).2.2.1) (fun j => (H j).2.2.2.2)
    have eq : Limits.Pi.map a ≫ Limits.Pi.map b = Limits.Pi.map g := by
      rw [map_product_comp,show (fun j => a j ≫ b j) = g from funext fun j => (H j).1]
    rw [← eq]
    change Etale ((Limits.Pi.map a).left ≫ (Limits.Pi.map b).left)
    infer_instance


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {B : Scheme.{0}} (U : Over B) (n : ℕ)

abbrev power := ∏ᶜ (fun _ : Fin n => U)
abbrev view := Scheme.Etale.forget U.left ⋙ Over.map U.hom
def toBase (X : U.left.Etale) : (view U).obj X ⟶ U :=
  Over.homMk ((Scheme.Etale.forget _).obj X).hom rfl

theorem toBase_natural {X Y : U.left.Etale} (f : X ⟶ Y) :
    (view U).map f ≫ toBase U Y = toBase U X :=
  Over.OverMorphism.ext (Over.w ((Scheme.Etale.forget _).map f))

abbrev boxMap (X : Fin n → U.left.Etale) : (∏ᶜ fun i => (view U).obj (X i)) ⟶ power U n :=
  Limits.Pi.map fun i => toBase U (X i)

instance box_etale (X : Fin n → U.left.Etale) : Etale (boxMap U n X).left :=
  etale_product _ fun i => (X i).prop

def boxObj (X : Fin n → U.left.Etale) : (power U n).left.Etale :=
  Scheme.Etale.mk (boxMap U n X).left

abbrev coordinateMap {X Y : Fin n → U.left.Etale} (f : X ⟶ Y) :=
  Limits.Pi.map (fun i => (view U).map (f i))

theorem box_comm {X Y : Fin n → U.left.Etale} (f : X ⟶ Y) :
    coordinateMap U n f ≫ boxMap U n Y = boxMap U n X := by
  unfold coordinateMap boxMap
  rw [map_product_comp]
  simp only [toBase_natural]

def boxHom {X Y : Fin n → U.left.Etale} (f : X ⟶ Y) : boxObj U n X ⟶ boxObj U n Y :=
  MorphismProperty.Over.homMk (coordinateMap U n f).left
    (congrArg (fun h => (Over.forget B).map h) (box_comm U n f)) (by trivial)

def boxFunctor : (Fin n → U.left.Etale) ⥤ (power U n).left.Etale where
  obj := boxObj U n
  map := boxHom U n
  map_id X := by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    change (coordinateMap U n (𝟙 X)).left = 𝟙 _
    have h : coordinateMap U n (𝟙 X) = 𝟙 _ := by
      apply Pi.hom_ext
      intro i
      rw [Category.id_comp,coordinateMap,Limits.Pi.map_π]
      change _ ≫ (view U).map (𝟙 (X i)) = _
      simp
    rw [h]
    rfl
  map_comp {X Y Z} f g := by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    change (coordinateMap U n (f ≫ g)).left = (coordinateMap U n f ≫ coordinateMap U n g).left
    unfold coordinateMap
    rw [map_product_comp]
    simp only [Pi.comp_apply,Functor.map_comp]


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport
variable {B : Scheme.{0}} (U : Over B) (n : ℕ)

def diagMap : U ⟶ power U n := Pi.lift fun _ => 𝟙 U

theorem diag_natural {X Y : Over B} (f : X ⟶ Y) :
    diagMap X n ≫ Limits.Pi.map (fun _ : Fin n => f) = f ≫ diagMap Y n := by
  apply Pi.hom_ext
  intro i
  simp [diagMap]

abbrev diagBox := repeatObj U.left.Etale n ⋙ boxFunctor U n

def diagInto (X : U.left.Etale) :
    ((Scheme.Etale.forget _).obj X).left ⟶
      ((Scheme.Etale.forget _).obj ((diagBox U n).obj X)).left :=
  (diagMap ((view U).obj X) n).left

theorem diag_over (X : U.left.Etale) :
    diagInto U n X ≫ ((Scheme.Etale.forget _).obj ((diagBox U n).obj X)).hom =
      ((Scheme.Etale.forget _).obj X).hom ≫ (diagMap U n).left :=
  congrArg (fun h => (Over.forget B).map h) (diag_natural n (toBase U X))

theorem diag_comm {X Y : U.left.Etale} (f : X ⟶ Y) :
    diagInto U n X ≫ ((Scheme.Etale.forget _).map ((diagBox U n).map f)).left =
      ((Scheme.Etale.forget _).map f).left ≫ diagInto U n Y :=
  congrArg (fun h => (Over.forget B).map h) (diag_natural n ((view U).map f))

variable {F : Type} [Field F] (s : Spec (.of F) ⟶ U.left)

abbrev merged := s ≫ (diagMap U n).left

def diagLift (X : U.left.Etale) (x : (point s).fiber.obj X) :
    (point (merged U n s)).fiber.obj ((diagBox U n).obj X) :=
  Over.homMk (x.left ≫ diagInto U n X) (by
    rw [Category.assoc,diag_over,← Category.assoc]
    have hx : x.left ≫ ((Scheme.Etale.forget _).obj X).hom = geometric s := Over.w x
    rw [hx]
    exact Category.assoc _ _ _)

theorem diagLift_map {X Y : U.left.Etale} (f : X ⟶ Y) (x : (point s).fiber.obj X) :
    (point (merged U n s)).fiber.map ((diagBox U n).map f) (diagLift U n s X x) =
      diagLift U n s Y ((point s).fiber.map f x) := by
  apply Over.OverMorphism.ext
  change (x.left ≫ diagInto U n X) ≫ _ =
    (x.left ≫ ((Scheme.Etale.forget _).map f).left) ≫ diagInto U n Y
  rw [Category.assoc,diag_comm,Category.assoc]

variable {R : Type} [CommRing R] (P : (power U n).left.Etaleᵒᵖ ⥤ ModuleCat.{0} R)

abbrev boxSections := (boxFunctor U n).op ⋙ P
abbrev repeatSections := alongDiagonal n (boxSections U n P)

def compareDiag : moduleFiber s (repeatSections U n P) ⟶ moduleFiber (merged U n s) P :=
  (point s).presheafFiberDesc
    (fun X x => (point (merged U n s)).toPresheafFiber _ (diagLift U n s X x) P) (by
      intro X Y f x
      change P.map ((diagBox U n).map f).op ≫ _ = _
      rw [GrothendieckTopology.Point.toPresheafFiber_w,diagLift_map])

theorem compareDiag_germ (X : U.left.Etale) (x : (point s).fiber.obj X) :
    (point s).toPresheafFiber X x (repeatSections U n P) ≫ compareDiag U n s P =
      (point (merged U n s)).toPresheafFiber _ (diagLift U n s X x) P := by
  unfold compareDiag
  apply GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc

theorem diagLift_galois (X : U.left.Etale) (x : (point s).fiber.obj X)
    (g : absoluteGaloisGroup F) :
    diagLift U n s X (galoisMap s g ≫ x) =
      galoisMap (merged U n s) g ≫ diagLift U n s X x := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

theorem compareDiag_action (g : absoluteGaloisGroup F) :
    (galoisStalk s (repeatSections U n P) g).asHom ≫ compareDiag U n s P =
      compareDiag U n s P ≫ (galoisStalk (merged U n s) P g).asHom := by
  apply (point s).presheafFiber_hom_ext
  intro X x
  rw [← Category.assoc,← Category.assoc,compareDiag_germ]
  have h (Y : Scheme.{0}) (t : Spec (.of F) ⟶ Y) (Q : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} R)
      (V : Y.Etale) (a : (point t).fiber.obj V) :
      (point t).toPresheafFiber V a Q ≫ (galoisStalk t Q g).asHom =
      (point t).toPresheafFiber V (galoisMap t g ≫ a) Q :=
    germ_action (point t) Q (movePoint (geometric t) (galoisPoint t g)) V a
  rw [h,h]
  exact (compareDiag_germ U n s P X (galoisMap s g ≫ x)).trans
    (congrArg (fun a => (point (merged U n s)).toPresheafFiber ((diagBox U n).obj X) a P)
      (diagLift_galois U n s X x g))

def compareProduct : independent s n (boxSections U n P) ⟶ moduleFiber (merged U n s) P :=
  (identify s n (boxSections U n P)).inv ≫ compareDiag U n s P

theorem compareProduct_action (g : absoluteGaloisGroup F) :
    (actions s n (boxSections U n P) (fun _ => g)).asHom ≫ compareProduct U n s P =
      compareProduct U n s P ≫ (galoisStalk (merged U n s) P g).asHom := by
  apply (cancel_epi (identify s n (boxSections U n P)).hom).mp
  rw [← Category.assoc,← identify_action,Category.assoc,compareProduct,
    Iso.hom_inv_id_assoc,← Category.assoc _ _ (galoisStalk _ _ _).asHom,
    Iso.hom_inv_id_assoc]
  exact compareDiag_action U n s P g


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (n : ℕ) (P : (Fin n → S.Etale)ᵒᵖ ⥤ ModuleCat.{0} R)

def commonGerm (X : S.Etale) (x : (point s).fiber.obj X) :
    (alongDiagonal n P).obj (op X) →ₗ[R] independent s n P :=
  (germ (point s) n P (fun _ => (point s).fiber.elementsMk X x)).hom

theorem exists_common (v : independent s n P) : ∃ (X : S.Etale)
    (x : (point s).fiber.obj X) (y : (alongDiagonal n P).obj (op X)), commonGerm s n P X x y = v := by
  let e := identify s n P
  obtain ⟨X,x,y,hy⟩ := every_germ s (alongDiagonal n P) (e.inv.hom v)
  refine ⟨X,x,y,?_⟩
  have h : e.hom.hom (EtaleTransport.germ s (alongDiagonal n P) X x y) = commonGerm s n P X x y :=
    ConcreteCategory.congr_hom (identify_germ s n P X x) y
  rw [← h,hy]
  exact ConcreteCategory.congr_hom e.inv_hom_id v

theorem independent_fixed (v : independent s n P) :
    ∃ H : Subgroup (absoluteGaloisGroup F), IsOpen (H : Set (absoluteGaloisGroup F)) ∧
      ∀ g : Fin n → absoluteGaloisGroup F, (∀ i, g i ∈ H) → independentRep s n P g v = v := by
  obtain ⟨X,x,y,rfl⟩ := exists_common s n P v
  obtain ⟨H,ho,h⟩ := lift_open s X.hom x.left (Over.w x)
  refine ⟨H,ho,?_⟩
  intro g hg
  have e : (fun i => galoisMap s (g i) ≫ x) = fun _ => x :=
    funext fun i => Over.OverMorphism.ext (h _ (hg i))
  let f : (Fin n → (point s).fiber.obj X) → independent s n P :=
    fun z => (germ (point s) n P (fun i => (point s).fiber.elementsMk X (z i))).hom y
  exact (independent_germ s n P g (fun _ => (point s).fiber.elementsMk X x) y).trans
    (congrArg f e)

theorem independent_smooth (v : independent s n P) :
    IsLocallyConstant (fun g => independentRep s n P g v) := by
  obtain ⟨H,ho,h⟩ := independent_fixed s n P v
  intro t
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have o : IsOpen (⋂ i, {x : Fin n → absoluteGaloisGroup F | (g⁻¹*x) i ∈ H}) :=
    isOpen_iInter_of_finite fun i => ho.preimage ((continuous_apply i).comp
      (continuous_const.mul continuous_id))
  apply Filter.mem_of_superset (o.mem_nhds (x := g) (by simp))
  intro x hx
  change independentRep s n P x v ∈ t
  rw [← mul_inv_cancel_left g x,map_mul,mul_apply_eq_comp,h (g⁻¹*x) (fun i => Set.mem_iInter.mp hx i)]
  exact hg


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (n : ℕ) (P : (Fin n → S.Etale)ᵒᵖ ⥤ ModuleCat.{0} R)

abbrev diagonalFiber := moduleFiber s (alongDiagonal n P)
def onDiagonal : Representation R (Fin n → absoluteGaloisGroup F) (diagonalFiber s n P) where
  toFun g := ((identify s n P).inv.hom).comp ((independentRep s n P g).comp
    (identify s n P).hom.hom)
  map_one' := by
    apply LinearMap.ext
    intro x
    rw [map_one]
    exact ConcreteCategory.congr_hom (identify s n P).hom_inv_id x
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    rw [map_mul]
    simp only [mul_apply_eq_comp,LinearMap.comp_apply]
    have cancel (y : independent s n P) :
        (identify s n P).hom.hom ((identify s n P).inv.hom y) = y :=
      ConcreteCategory.congr_hom (identify s n P).inv_hom_id y
    rw [cancel]

theorem diagonal_smooth (x : diagonalFiber s n P) :
    IsLocallyConstant (fun g => onDiagonal s n P g x) :=
  (independent_smooth s n P ((identify s n P).hom.hom x)).comp _

theorem diagonal_agrees (a : absoluteGaloisGroup F) :
    onDiagonal s n P (fun _ => a) = stalkRepresentation s (alongDiagonal n P) a := by
  have e := identify_action s n P a
  have m := congrArg (fun f => f ≫ (identify s n P).inv) e
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at m
  exact congrArg ModuleCat.Hom.hom m.symm

theorem diagonal_refine (g : Fin n → absoluteGaloisGroup F) (X Y : S.Etale)
    (x : (point s).fiber.obj X) (y : (point s).fiber.obj Y) (u : Fin n → (Y ⟶ X))
    (h : ∀ i, (point s).fiber.map (u i) y = galoisMap s (g i) ≫ x)
    (v : (alongDiagonal n P).obj (op X)) :
    onDiagonal s n P g (EtaleTransport.germ s (alongDiagonal n P) X x v) =
      EtaleTransport.germ s (alongDiagonal n P) Y y
        ((P.map (Quiver.Hom.op (show (fun _ : Fin n => Y) ⟶ (fun _ => X) from u))).hom v) := by
  let a : Lifts (point s) n := fun _ => (point s).fiber.elementsMk X x
  let b : Lifts (point s) n := fun _ => (point s).fiber.elementsMk Y y
  let f : b ⟶ (changeLifts (point s) n (moves s n g)).obj a :=
    fun i => Functor.Elements.homMk (u i) (h i)
  have m := colimit.w ((forgetLifts (point s) n).op ⋙ P) f.op
  have he := ConcreteCategory.congr_hom (identify_germ s n P X x) v
  change (identify s n P).hom.hom (EtaleTransport.germ s (alongDiagonal n P) X x v) =
    (germ (point s) n P a).hom v at he
  change (identify s n P).inv.hom (independentRep s n P g
    ((identify s n P).hom.hom (EtaleTransport.germ s (alongDiagonal n P) X x v))) = _
  rw [he]
  refine (congrArg (identify s n P).inv.hom (independent_germ s n P g a v)).trans ?_
  have hm := ConcreteCategory.congr_hom m v
  have z := (identify_germ s n P Y y)
  have ez := congrArg (fun t => t ≫ (identify s n P).inv) z
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at ez
  exact (congrArg (identify s n P).inv.hom hm.symm).trans
    (ConcreteCategory.congr_hom ez.symm _)

theorem refine_lifts (g : Fin n → absoluteGaloisGroup F)
    (X : S.Etale) (x : (point s).fiber.obj X) :
    ∃ (Y : S.Etale) (y : (point s).fiber.obj Y) (u : Fin n → (Y ⟶ X)),
      ∀ i, (point s).fiber.map (u i) y = galoisMap s (g i) ≫ x := by
  let t : Lifts (point s) n := fun i => (point s).fiber.elementsMk X (galoisMap s (g i) ≫ x)
  obtain ⟨y,⟨a⟩⟩ := ((Functor.initial_iff_of_isCofiltered
    (repeatObj (point s).fiber.Elements n)).mp inferInstance).1 t
  exact ⟨y.1,y.2,fun i => (a i).hom,fun i => (a i).map_val⟩





end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
open ResearchSupport.Defs.Ramanujan.C3.LegGeometry
open ResearchSupport.Defs.Ramanujan.C3.EtaleTransport

theorem Conjectures.GeneralizedRamanujan.IndependentEtaleLegs : (by
  classical
  exact ∀ (S : AlgebraicGeometry.Scheme.{0}) (F : Type) [Field F] (s : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of F)) S) (R : Type) [CommRing R] (n : ℕ) (P : CategoryTheory.Functor (Opposite (Fin n → S.Etale)) (ModuleCat.{0} R)), let d : CategoryTheory.Functor S.Etale (Fin n → S.Etale) := CategoryTheory.Functor.pi' (fun _ : Fin n => CategoryTheory.Functor.id S.Etale); let Q := d.op.comp P; let Φ := AlgebraicGeometry.Scheme.pointSmallEtale (ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.geometric s); ∃! ρ : Representation R (Fin n → Field.absoluteGaloisGroup F) (ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.moduleFiber s Q), (∀ v, IsLocallyConstant fun g => ρ g v) ∧ (∀ a, ρ (fun _ => a) = ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.stalkRepresentation s Q a) ∧ ∀ (g : Fin n → Field.absoluteGaloisGroup F) (X Y : S.Etale) (x : Φ.fiber.obj X) (y : Φ.fiber.obj Y) (u : Fin n → Quiver.Hom Y X), (∀ i, Φ.fiber.map (u i) y = CategoryTheory.CategoryStruct.comp (ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.galoisMap s (g i)) x) → ∀ v : Q.obj (Opposite.op X), ρ g (ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.germ s Q X x v) = ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.germ s Q Y y ((P.map (Quiver.Hom.op (show Quiver.Hom (d.obj Y) (d.obj X) from u))).hom v)) := by
  intro S F _ s R _ n P d Q Φ
  refine ⟨onDiagonal s n P,⟨diagonal_smooth s n P,diagonal_agrees s n P,diagonal_refine s n P⟩,?_⟩
  intro ρ h
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  obtain ⟨X,x,w,rfl⟩ := every_germ s Q v
  obtain ⟨Y,y,u,hu⟩ := refine_lifts s n g X x
  exact (h.2.2 g X Y x y u hu w).trans (diagonal_refine s n P g X Y x y u hu w).symm
