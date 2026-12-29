import Mathlib
open CategoryTheory

lemma shOrbit (E : Type) [Category.{0} E] (G : Type) [CommGroup G] (T : G → E ⥤ E)
    (hdiv : ∀ (n : ℕ) (g : G), 0 < n → ∃ h : G, h ^ n = g)
    (h1 : ∀ X, Nonempty ((T 1).obj X ≅ X))
    (hm : ∀ g h X, Nonempty ((T (g*h)).obj X ≅ (T g).obj ((T h).obj X)))
    (X : E) (n : ℕ) (R : Fin n → E)
    (hor : ∀ g, ∃ t, Nonempty ((T g).obj X ≅ R t)) (g : G) :
    Nonempty ((T g).obj X ≅ X) := by
  classical
  obtain ⟨a, rfl⟩ := hdiv n.factorial g (Nat.factorial_pos n)
  choose t ht using fun i : Fin (n+1) => hor (a ^ i.val)
  have hne : ¬ Function.Injective t := by
    intro h
    have hf := Fintype.card_le_of_injective t h
    simp at hf
  obtain ⟨i,j,hij,he⟩ : ∃ i j : Fin (n+1), i < j ∧ t i = t j := by
    unfold Function.Injective at hne
    push Not at hne
    obtain ⟨i,j,hij,hn⟩ := hne
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨i,j,h,hij⟩
    · exact ⟨j,i,h,hij.symm⟩
  have hfix : Nonempty ((T (a ^ (j.val - i.val))).obj X ≅ X) := by
    obtain ⟨u⟩ := ht i
    obtain ⟨v⟩ := ht j
    rw [he] at u
    obtain ⟨d⟩ := hm (a ^ i.val)⁻¹ (a ^ j.val) X
    obtain ⟨e⟩ := hm (a ^ i.val)⁻¹ (a ^ i.val) X
    obtain ⟨f⟩ := h1 X
    rw [inv_mul_cancel] at e
    have ee : a ^ (j.val - i.val) = (a ^ i.val)⁻¹ * a ^ j.val := by
      rw [← inv_mul_cancel_left (a ^ i.val) (a ^ (j.val - i.val)), ← pow_add, Nat.add_sub_of_le (show i.val ≤ j.val from hij.le)]
    rw [ee]
    exact ⟨d.trans (((T (a ^ i.val)⁻¹).mapIso (v.trans u.symm)).trans (e.symm.trans f))⟩
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < j.val - i.val by omega)
    (show j.val - i.val ≤ n by omega)
  rw [hk, pow_mul]
  clear hk
  induction k with
  | zero => simpa using h1 X
  | succ k ih =>
    rw [pow_succ]
    obtain ⟨u⟩ := hm ((a ^ (j.val - i.val)) ^ k) (a ^ (j.val - i.val)) X
    exact ⟨u.trans (((T ((a ^ (j.val - i.val)) ^ k)).mapIso hfix.some).trans ih.some)⟩


open CategoryTheory
set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.ScalarHomothetyEigensummandComparison : (by
  classical
  exact
    ∀ (C D E : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D]
      [CategoryTheory.Category.{0} E]
      (A B : CategoryTheory.Functor C D)
      (I : Type) (G : I → Type) [∀ i, CommGroup (G i)]
      (base : I → CategoryTheory.Functor C E)
      (pull : ∀ i, G i → CategoryTheory.Functor E E),
      let H := fun {F : Type} [CategoryTheory.Category.{0} F] (X Y : F) =>
        Quiver.Hom X Y
      let c := fun {F : Type} [CategoryTheory.Category.{0} F] {X Y Z : F}
        (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
      let e := fun {F : Type} [CategoryTheory.Category.{0} F] (X : F) =>
        CategoryTheory.CategoryStruct.id X
      let iso := fun (X Y : E) => Nonempty (CategoryTheory.Iso X Y)
      let summand := fun {F : Type} [CategoryTheory.Category.{0} F] (X Y : F) =>
        ∃ (j : H X Y) (p : H Y X), c j p = e X
      let stable := fun X : C => ∀ i g,
        iso ((pull i g).obj ((base i).obj X)) ((base i).obj X)
      (∀ i (n : ℕ) (g : G i), (0 < n → ∃ h : G i, h ^ (n : ℕ) = g)) →
      (∀ i X, iso ((pull i 1).obj X) X) →
      (∀ i g h X, iso ((pull i (g*h)).obj X)
        ((pull i g).obj ((pull i h).obj X))) →
      (∀ X Y : C, ∀ f g : H X Y, A.map (f+g) = A.map f + A.map g ∧
        B.map (f+g) = B.map f + B.map g) →
      (∀ X, (stable X → Nonempty (CategoryTheory.Iso (A.obj X) (B.obj X)))) →
      ∀ (P : C), stable P →
        (∀ i, ∃ (n : ℕ) (R : Fin n → E),
          ∀ X : E, (summand X ((base i).obj P) → ∃ t, iso X (R t))) →
        (∀ X : C, (summand X P → stable X)) ∧
        ∀ (J : Type) [Fintype J] (X : J → C)
          (j : ∀ t, H (X t) P) (p : ∀ t, H P (X t)),
          (∀ t, c (j t) (p t) = e (X t)) →
          (∀ t u, (t ≠ u → c (j t) (p u) = 0)) →
          (∑ t, c (p t) (j t)) = e P →
          ∃ (d : CategoryTheory.Iso (A.obj P) (B.obj P))
            (a : ∀ t, CategoryTheory.Iso (A.obj (X t)) (B.obj (X t))),
            ∀ t, c (A.map (j t)) d.hom = c (a t).hom (B.map (j t)) ∧
              c d.hom (B.map (p t)) = c (A.map (p t)) (a t).hom ∧
              c (A.map (c (p t) (j t))) d.hom =
                c d.hom (B.map (c (p t) (j t)))) := by
  classical
  intro C D E _ _ _ _ _ A B I G _ base pull H c e iso summand stable hdiv h1 hm hadd hcmp P hP hfinite
  have hstable : ∀ X : C, summand X P → stable X := by
    rintro X ⟨j,p,hjp⟩ i g
    obtain ⟨n,R,hR⟩ := hfinite i
    refine shOrbit E (G i) (pull i) (hdiv i) (h1 i) (hm i) ((base i).obj X) n R ?_ g
    intro u
    apply hR
    obtain ⟨a⟩ := hP i u
    refine ⟨(pull i u).map ((base i).map j) ≫ a.hom,
      a.inv ≫ (pull i u).map ((base i).map p),?_⟩
    change j ≫ p = 𝟙 X at hjp
    change ((pull i u).map ((base i).map j) ≫ a.hom) ≫
      (a.inv ≫ (pull i u).map ((base i).map p)) = 𝟙 _
    rw [Category.assoc,a.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp,hjp]
    simp
  refine ⟨hstable,?_⟩
  intro J _ X j p hdiag hoff htot
  change ∀ t, j t ≫ p t = 𝟙 (X t) at hdiag
  change ∀ t u, t ≠ u → j t ≫ p u = 0 at hoff
  change (∑ t, p t ≫ j t) = 𝟙 P at htot
  letI : A.Additive := ⟨fun {X Y f g} => (hadd X Y f g).1⟩
  letI : B.Additive := ⟨fun {X Y f g} => (hadd X Y f g).2⟩
  let a : ∀ t, A.obj (X t) ≅ B.obj (X t) :=
    fun t => Classical.choice (hcmp _ (hstable (X t) ⟨j t,p t,hdiag t⟩))
  let f : A.obj P ⟶ B.obj P := ∑ t, A.map (p t) ≫ (a t).hom ≫ B.map (j t)
  let r : B.obj P ⟶ A.obj P := ∑ t, B.map (p t) ≫ (a t).inv ≫ A.map (j t)
  have hj (t : J) : A.map (j t) ≫ f = (a t).hom ≫ B.map (j t) := by
    unfold f
    rw [Preadditive.comp_sum,Finset.sum_eq_single t]
    · rw [← Category.assoc,← Functor.map_comp,hdiag,CategoryTheory.Functor.map_id,Category.id_comp]
    · intro u _ hu
      rw [← Category.assoc,← Functor.map_comp,hoff t u hu.symm]
      simp
    · simp
  have hp (t : J) : f ≫ B.map (p t) = A.map (p t) ≫ (a t).hom := by
    unfold f
    rw [Preadditive.sum_comp,Finset.sum_eq_single t]
    · rw [Category.assoc,Category.assoc,← Functor.map_comp,hdiag,CategoryTheory.Functor.map_id,Category.comp_id]
    · intro u _ hu
      rw [Category.assoc,Category.assoc,← Functor.map_comp,hoff u t hu]
      simp
    · simp
  have hf : f ≫ r = 𝟙 (A.obj P) := by
    unfold r
    rw [Preadditive.comp_sum]
    have he := congrArg (fun z => A.map z) htot
    simp only [Functor.map_sum,Functor.map_comp,CategoryTheory.Functor.map_id] at he
    rw [← he]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Category.assoc,hp,Category.assoc,Iso.hom_inv_id_assoc]
  have hr : r ≫ f = 𝟙 (B.obj P) := by
    unfold r
    rw [Preadditive.sum_comp]
    have he := congrArg (fun z => B.map z) htot
    simp only [Functor.map_sum,Functor.map_comp,CategoryTheory.Functor.map_id] at he
    rw [← he]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Category.assoc,Category.assoc,hj,Iso.inv_hom_id_assoc]
  refine ⟨⟨f,r,hf,hr⟩,a,fun t => ⟨hj t,hp t,?_⟩⟩
  change A.map (p t ≫ j t) ≫ f = f ≫ B.map (p t ≫ j t)
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,hj,← Category.assoc f,hp,Category.assoc]


