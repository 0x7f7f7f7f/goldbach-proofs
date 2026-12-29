import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

private theorem sq_group (G : Type) [Group G] [Fintype G] (S T : Type) (f : S → T)
    (W : Type) [AddCommGroup W] (act : G → W ≃+ W) (pr : W →+ W)
    (i : S → W) (k : T → W)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g*h) x = act g (act h x))
    (hpr : ∀ x, pr (pr x) = pr x)
    (hoff : ∀ g x, g ≠ 1 → pr (act g (pr x)) = 0)
    (hsum : ∀ x, ∑ g : G, act g (pr (act (g⁻¹) x)) = x)
    (hi : Function.Injective i) (hk : Function.Injective k)
    (hri : ∀ x, x ∈ Set.range i ↔ ∀ g : G, act g x = x)
    (hrk : ∀ x, x ∈ Set.range k ↔ pr x = x)
    (hf : ∀ t, k (f t) = pr (i t)) : Function.Bijective f := by
  constructor
  · intro a b hab
    have hfix (s : S) (g : G) : act g (i s) = i s :=
      (hri (i s)).mp ⟨s, rfl⟩ g
    apply hi
    rw [← hsum (i a), ← hsum (i b)]
    apply Finset.sum_congr rfl
    intro g _
    rw [hfix a, hfix b, ← hf a, ← hf b, hab]
  · intro t
    let x := ∑ g : G, act g (pr (k t))
    have hx (h : G) : act h x = x := by
      dsimp only [x]
      rw [map_sum]
      calc
        _ = ∑ g : G, act (h*g) (pr (k t)) :=
          Finset.sum_congr rfl (fun g _ => (hmul h g (pr (k t))).symm)
        _ = _ := Equiv.sum_comp (Equiv.mulLeft h) (fun g => act g (pr (k t)))
    have hkt : pr (k t) = k t := (hrk (k t)).mp ⟨t, rfl⟩
    have hpx : pr x = k t := by
      dsimp only [x]
      rw [map_sum, Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _)]
      · rw [hone, hpr, hkt]
      · exact fun g _ hg => hoff g (k t) hg
    obtain ⟨s, hs⟩ := (hri x).mpr hx
    exact ⟨s, hk ((hf s).trans ((congrArg pr hs).trans hpx))⟩

open CategoryTheory

private theorem sq_post {Z : Type} [Category.{0} Z] {X Y : Z} (a : X ⟶ Y)
    (h : ∀ W : Z, Function.Bijective (fun t : W ⟶ X => t ≫ a)) :
    IsIso a := by
  obtain ⟨r,hr⟩ := (h Y).2 (𝟙 Y)
  change r ≫ a = 𝟙 Y at hr
  refine ⟨⟨r,?_,hr⟩⟩
  apply (h X).1
  change (a ≫ r) ≫ a = 𝟙 X ≫ a
  rw [Category.assoc,hr,Category.comp_id,Category.id_comp]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.SpecifiedQuotientAndCoherentDiagramColimit : (by
  classical
  exact
    ∀ (G : Type) [Group G] [Fintype G]
      (D C H : Type) [CategoryTheory.Category.{0} D]
      [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} H]
      (M : CategoryTheory.Functor D C) (U : CategoryTheory.Functor C D)
      (F : CategoryTheory.Functor D H)
      (n : ∀ X, Quiver.Hom X (U.obj (M.obj X)))
      (e : ∀ Y, Quiver.Hom (M.obj (U.obj Y)) Y),
      let c := fun {B : Type} [CategoryTheory.Category.{0} B] {X Y Z : B}
        (f : Quiver.Hom X Y) (g : Quiver.Hom Y Z) =>
          CategoryTheory.CategoryStruct.comp f g
      let one := fun {B : Type} [CategoryTheory.Category.{0} B] (X : B) =>
        CategoryTheory.CategoryStruct.id X
      (∀ (X Y : D) (f : Quiver.Hom X Y),
        c (n X) (U.map (M.map f)) = c f (n Y)) →
      (∀ (X Y : C) (f : Quiver.Hom X Y),
        c (M.map (U.map f)) (e Y) = c (e X) f) →
      (∀ X, c (M.map (n X)) (e (M.obj X)) = one (M.obj X)) →
      (∀ (X Y : D) (f : Quiver.Hom X Y), CategoryTheory.IsIso (F.map f) →
        CategoryTheory.IsIso f) →
      (∀ X : D,
        let Y := F.obj (U.obj (M.obj X))
        ∃ (r : Quiver.Hom Y (F.obj X)),
          c (F.map (n X)) r = one (F.obj X) ∧
          ∃ (V Z : Type) (_ : CategoryTheory.Category.{0} V)
            (_ : CategoryTheory.Category.{0} Z) (J : Type)
            (visit : J → CategoryTheory.Functor V Z)
            (forget : V → Quiver.Hom Y Y)
            (P Q : V) (a : Quiver.Hom P Q),
            (∀ (p q : V) (b : Quiver.Hom p q), CategoryTheory.IsIso b →
              forget p = forget q) ∧
            (∀ (p q : V) (b : Quiver.Hom p q),
              (∀ j, CategoryTheory.IsIso ((visit j).map b)) →
                CategoryTheory.IsIso b) ∧
            forget P = c r (F.map (n X)) ∧
            forget Q = one Y ∧
            ∀ (j : J) (T : Z),
              ∃ (W : Type) (_ : AddCommGroup W)
                (act : G → W ≃+ W) (pr : W →+ W)
                (i : Quiver.Hom T ((visit j).obj P) → W)
                (k : Quiver.Hom T ((visit j).obj Q) → W),
                (∀ x, act 1 x = x) ∧
                (∀ g h x, act (g*h) x = act g (act h x)) ∧
                (∀ x, pr (pr x) = pr x) ∧
                (∀ g x, (g ≠ 1 → pr (act g (pr x)) = 0)) ∧
                (∀ x, ∑ g : G, act g (pr (act (g⁻¹) x)) = x) ∧
                Function.Injective i ∧ Function.Injective k ∧
                (∀ x, x ∈ Set.range i ↔ ∀ g : G, act g x = x) ∧
                (∀ x, x ∈ Set.range k ↔ pr x = x) ∧
                ∀ t, k (c t ((visit j).map a)) = pr (i t)) →
      (∀ X, CategoryTheory.IsIso (n X)) ∧
      (∀ X Y : D, Function.Bijective
        (fun f : Quiver.Hom X Y => M.map f)) ∧
      ∀ (A : Type) [CategoryTheory.Category.{0} A] (B L : A)
        (s : D) (d : A → D) (cmp : Quiver.Hom L B)
        (f : ∀ T, Quiver.Hom B T ≃ Quiver.Hom s (d T))
        (g : ∀ T, Quiver.Hom L T ≃ Quiver.Hom (M.obj s) (M.obj (d T))),
        (∀ T u, g T (c cmp u) = M.map (f T u)) →
        CategoryTheory.IsIso cmp ∧
        ∃! v : Quiver.Hom B L, c v cmp = one B ∧ c cmp v = one L) := by
  classical
  intro G _ _ D C H _ _ _ M U F n e c one hn he htri href hraw
  dsimp only [c,one] at hn he htri hraw ⊢
  have hiso (X : D) : IsIso (n X) := by
    apply href
    obtain ⟨r,hr,V,Z,instV,instZ,J,visit,forget,P,Q,a,hforget,hvisit,hP,hQ,ht⟩ := hraw X
    have ha : IsIso a := by
      apply hvisit
      intro j
      apply sq_post
      intro T
      obtain ⟨W,instW,act,pr,i,k,h1,hm,hp,ho,hs,hi,hk,hri,hrk,hf⟩ := ht j T
      exact sq_group G _ _ _ W act pr i k h1 hm hp ho hs hi hk hri hrk hf
    exact ⟨⟨r,hr,hP.symm.trans ((hforget P Q a ha).trans hQ)⟩⟩
  have hb (X Y : D) : Function.Bijective (fun f : X ⟶ Y => M.map f) := by
    letI := hiso X
    letI := hiso Y
    constructor
    · intro f g hfg
      apply (cancel_mono (n Y)).mp
      change M.map f = M.map g at hfg
      rw [← hn X Y f,← hn X Y g,hfg]
    · intro a
      have hi : M.map (inv (n Y)) = e (M.obj Y) := by
        apply (cancel_epi (M.map (n Y))).mp
        rw [← M.map_comp,IsIso.hom_inv_id,M.map_id,htri]
      refine ⟨n X ≫ U.map a ≫ inv (n Y),?_⟩
      change M.map (n X ≫ U.map a ≫ inv (n Y)) = a
      rw [M.map_comp,M.map_comp,hi,he,← Category.assoc,htri,Category.id_comp]
  refine ⟨hiso,hb,?_⟩
  intro A _ B L s d cmp f g hcomp
  have hc (T : A) : Function.Bijective (fun t : B ⟶ T => cmp ≫ t) := by
    constructor
    · intro t t' heq
      apply (f T).injective
      apply (hb s (d T)).1
      change cmp ≫ t = cmp ≫ t' at heq
      change M.map (f T t) = M.map (f T t')
      rw [← hcomp T t,← hcomp T t',heq]
    · intro t
      obtain ⟨v,hv⟩ := (hb s (d T)).2 (g T t)
      obtain ⟨w,rfl⟩ := (f T).surjective v
      refine ⟨w,(g T).injective ?_⟩
      exact (hcomp T w).trans hv
  obtain ⟨v,hv⟩ := (hc L).2 (𝟙 L)
  change cmp ≫ v = 𝟙 L at hv
  have hv' : v ≫ cmp = 𝟙 B := by
    apply (hc B).1
    change cmp ≫ v ≫ cmp = cmp ≫ 𝟙 B
    rw [← Category.assoc,hv,Category.id_comp,Category.comp_id]
  exact ⟨⟨⟨v,hv,hv'⟩⟩,v,⟨hv',hv⟩,fun w hw => (hc L).1 (hw.2.trans hv.symm)⟩
