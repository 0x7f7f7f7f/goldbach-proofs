import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Whiskering

open CategoryTheory
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V224Part2ChartDescentForUlaRestriction : (by
  classical
  exact
    ∀ (U C D : Type)
      [CategoryTheory.Category.{0} U] [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} D]
      (inU : CategoryTheory.Functor U C)
      (res : CategoryTheory.Functor C D) (star : CategoryTheory.Functor D C)
      (adj : CategoryTheory.Adjunction res star)
      (I : Type) (T : I → Type) [∀ i, CategoryTheory.Category.{0} (T i)]
      (chart : ∀ i, CategoryTheory.Functor C (T i)) (acyclic : ∀ i, T i → Prop),
      let r := inU.comp res
      let H := fun x y : U => Quiver.Hom x y
      (∀ x y, Function.Bijective (fun f : H x y => inU.map f)) →
      (∀ X Y (f : Quiver.Hom X Y),
        ((∀ i, CategoryTheory.IsIso ((chart i).map f)) → CategoryTheory.IsIso f)) →
      (∀ X, ((∀ i, acyclic i ((chart i).obj X)) ↔
        ∃ u, Nonempty (CategoryTheory.Iso (inU.obj u) X))) →
      (∀ X i, (acyclic i ((chart i).obj X) →
        CategoryTheory.IsIso ((chart i).map (adj.unit.app X)))) →
      (∀ Z i, acyclic i ((chart i).obj (star.obj Z))) →
      (∀ Z, CategoryTheory.IsIso (adj.counit.app Z)) →
      (∀ X Y, Function.Bijective (fun f : H X Y => r.map f)) ∧
      (∃ j : CategoryTheory.Functor D U,
        Nonempty (CategoryTheory.Iso (j.comp inU) star) ∧
        Nonempty (CategoryTheory.Iso (j.comp r) (CategoryTheory.Functor.id D)) ∧
        Nonempty (CategoryTheory.Iso (r.comp j) (CategoryTheory.Functor.id U))) ∧
      (∀ X Y : U, ∀ h : CategoryTheory.Iso (r.obj X) (r.obj Y),
        ∃! e : CategoryTheory.Iso X Y, r.map e.hom = h.hom) ∧
      ∀ (A : Type) [CategoryTheory.Category.{0} A]
        (P Q : CategoryTheory.Functor A U)
        (α : Quiver.Hom (P.comp r) (Q.comp r)),
        ∃! β : Quiver.Hom P Q,
          (∀ i, r.map (β.app i) = α.app i) ∧
          (CategoryTheory.IsIso α → CategoryTheory.IsIso β)) := by
  classical
  intro U C D _ _ _ inU res star adj I T _ chart acyclic r H
    hin hdetect hchart hlocal hstar hcounit
  have hu (X : U) : IsIso (adj.unit.app (inU.obj X)) := by
    apply hdetect
    intro i
    exact hlocal _ i ((hchart _).mpr ⟨X, ⟨Iso.refl _⟩⟩ i)
  have hnat {X Y : U} (f : X ⟶ Y) :
      adj.homEquiv (inU.obj X) (r.obj Y) (r.map f) =
        inU.map f ≫ adj.unit.app (inU.obj Y) :=
    (adj.unit.naturality (inU.map f)).symm
  have hbij (X Y : U) : Function.Bijective (fun f : X ⟶ Y => r.map f) := by
    constructor
    · intro f g hfg
      apply (hin X Y).1
      apply (cancel_mono (adj.unit.app (inU.obj Y))).mp
      exact (hnat f).symm.trans
        ((congrArg (adj.homEquiv (inU.obj X) (r.obj Y)) hfg).trans (hnat g))
    · intro g
      obtain ⟨f, hf⟩ := (hin X Y).2
        (adj.homEquiv (inU.obj X) (r.obj Y) g ≫ inv (adj.unit.app (inU.obj Y)))
      refine ⟨f, ?_⟩
      apply (adj.homEquiv (inU.obj X) (r.obj Y)).injective
      change inU.map f = _ at hf
      rw [hnat f, hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  letI : r.Faithful := ⟨fun h => (hbij _ _).1 h⟩
  letI : r.Full := ⟨(hbij _ _).2⟩
  letI : r.EssSurj := by
    constructor
    intro Z
    obtain ⟨X, ⟨e⟩⟩ := (hchart (star.obj Z)).mp (hstar Z)
    exact ⟨X, ⟨res.mapIso e ≪≫ asIso (adj.counit.app Z)⟩⟩
  letI : r.IsEquivalence := {}
  refine ⟨hbij, ?_, ?_, ?_⟩
  · let η : inU ≅ r ⋙ star := NatIso.ofComponents
      (fun X => asIso (adj.unit.app (inU.obj X)))
      (fun f => adj.unit.naturality (inU.map f))
    refine ⟨r.inv, ⟨?_⟩, ⟨r.asEquivalence.counitIso⟩, ⟨r.asEquivalence.unitIso.symm⟩⟩
    exact Functor.isoWhiskerLeft r.inv η ≪≫ (Functor.associator r.inv r star).symm ≪≫
      Functor.isoWhiskerRight r.asEquivalence.counitIso star ≪≫ star.leftUnitor
  · intro X Y h
    refine ⟨r.preimageIso h, r.map_preimage h.hom, ?_⟩
    intro e he
    exact Iso.ext (r.map_injective (he.trans (r.map_preimage h.hom).symm))
  · intro A _ P Q α
    let β : P ⟶ Q := {
      app := fun i => r.preimage (α.app i)
      naturality := by
        intro i j f
        apply r.map_injective
        rw [r.map_comp, r.map_comp, r.map_preimage, r.map_preimage]
        exact α.naturality f }
    have hb (i : A) : r.map (β.app i) = α.app i := r.map_preimage _
    refine ⟨β, ⟨hb, ?_⟩, ?_⟩
    · intro ha
      have hβ (i : A) : IsIso (β.app i) := by
        have hmap : IsIso (r.map (β.app i)) := by rw [hb]; infer_instance
        exact isIso_of_reflects_iso (β.app i) r
      exact NatIso.isIso_of_isIso_app β
    · intro γ hγ
      apply NatTrans.ext
      funext i
      exact r.map_injective ((hγ.1 i).trans (hb i).symm)
