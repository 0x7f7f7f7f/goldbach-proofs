import Mathlib

open CategoryTheory

private theorem splitFunctional {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (x : V →ₗ[A] A) (d : V) (h : x d = 1) :
    ∃ f : V ≃ (↥(LinearMap.ker x) × A),
      ∀ u, (f u).2 = x u ∧ ((f u).1 : V) = u - (x u) • d := by
  let f : V ≃ (↥(LinearMap.ker x) × A) := {
    toFun := fun u => (⟨u - (x u) • d, by simp [LinearMap.mem_ker, h]⟩, x u)
    invFun := fun z => z.1.val + z.2 • d
    left_inv := fun u => sub_add_cancel _ _
    right_inv := by
      rintro ⟨⟨u, hu⟩, t⟩
      rw [LinearMap.mem_ker] at hu
      apply Prod.ext
      · apply Subtype.ext
        simp [hu, h]
      · simp [hu, h] }
  exact ⟨f, fun _ => ⟨rfl, rfl⟩⟩

private theorem splitHyperplane {A : Type} [CommRing A] {e : ℕ}
    (w : Fin e → A) (η : (Fin e → A) →ₗ[A] A) (hw : η w = 1) :
    let P := (Fin e → A) →ₗ[A] A
    ∃ f : P ≃ ({z : P // z w = 0} × A),
      ∀ x, (f x).2 = x w ∧ ((f x).1 : P) = x - (x w) • η :=
  splitFunctional (show ((Fin e → A) →ₗ[A] A) →ₗ[A] A from
    { toFun := fun z => z w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) η hw

private theorem detectExact {L V W S T : Type} [Field L] [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] [AddCommGroup S] [Module L S]
    [AddCommGroup T] [Module L T] [Subsingleton S] [Subsingleton T]
    (f : V →ₗ[L] W) (l : S →ₗ[L] V) (r : W →ₗ[L] T)
    (hl : LinearMap.range l = LinearMap.ker f)
    (hr : LinearMap.range f = LinearMap.ker r) : Function.Bijective f := by
  have h₁ : l = 0 := by
    ext v
    exact (congrArg l (Subsingleton.elim v 0)).trans (map_zero l)
  have h₂ : r = 0 := by ext; exact Subsingleton.elim _ _
  exact ⟨LinearMap.ker_eq_bot.mp (by rw [← hl, h₁, LinearMap.range_zero]),
    LinearMap.range_eq_top.mp (by rw [hr, h₂, LinearMap.ker_zero])⟩

set_option maxHeartbeats 1400000 in
theorem Conjectures.LanglandsBridges.VerticalNormalHyperplaneFourier : (by
  classical
  exact
    ∀ (e : ℕ), 0 < e →
      (∀ (R : Type) [CommRing R],
        let V := Fin e → R
        let P := V →ₗ[R] R
        (∀ (v w : V) (s : R) (a : Rˣ), v = s • w →
          v = (s*((a⁻¹ : Rˣ) : R)) • ((a : R) • w)) ∧
        (∀ (v : V) (x : P) (h : Rˣ), x v = h →
          ∃! z : R × V, v = z.1 • z.2 ∧ x z.2 = 1 ∧ z.1 = (h : R)) ∧
        (∀ (v w : V) (s : R) (x : P), v = s • w → x w = 1 → s = x v) ∧
        (∀ w : V, ∀ η : P, η w = 1 →
          ∃ f : P ≃ ({z : P // z w = 0} × R),
            ∀ x, (f x).2 = x w ∧ ((f x).1 : P) = x - (x w) • η) ∧
        (∀ (x : P) (d : V), x d = 1 →
          ∃ f : V ≃ (↥(LinearMap.ker x) × R),
            ∀ u, (f u).2 = x u ∧ ((f u).1 : V) = u - (x u) • d)) ∧
      ∀ (I C : Type) [CategoryTheory.Category.{0} I] [CategoryTheory.Category.{0} C]
        (R : Fin 4 → CategoryTheory.Functor I C)
        (a : ∀ i : Fin 3, Quiver.Hom (R i.castSucc) (R i.succ))
        (X : Type) (probe : X → CategoryTheory.Functor C Type)
        (L : Type) [Field L] [CharZero L]
        [∀ x Y, AddCommGroup ((probe x).obj Y)] [∀ x Y, Module L ((probe x).obj Y)]
        (S : Fin 3 → Bool → I → X → Type)
        [∀ i b j x, AddCommGroup (S i b j x)] [∀ i b j x, Module L (S i b j x)]
        (f : ∀ (i : Fin 3) j x, (probe x).obj ((R i.castSucc).obj j) →ₗ[L]
          (probe x).obj ((R i.succ).obj j))
        (l : ∀ (i : Fin 3) j x, S i false j x →ₗ[L] (probe x).obj ((R i.castSucc).obj j))
        (r : ∀ (i : Fin 3) j x, (probe x).obj ((R i.succ).obj j) →ₗ[L] S i true j x),
        (∀ (Y Z : C) (g : Quiver.Hom Y Z), (∀ x, Function.Bijective ((probe x).map g)) →
          CategoryTheory.IsIso g) →
        (∀ i j x, (∀ y, f i j x y = (probe x).map ((a i).app j) y) ∧
          LinearMap.range (l i j x) = LinearMap.ker (f i j x) ∧
          LinearMap.range (f i j x) = LinearMap.ker (r i j x)) →
        ∀ (G Y Z : Type) (O : G) (K : I → Y)
          (p n : Y → G) (plus minus : Y → Z) (star : G → Z) (zero : Z),
          (∀ y, p y = n y) → (∀ y, plus y = minus y) →
          (∀ y, minus y = star (n y)) → star O = zero →
          (∀ j, p (K j) = O) →
          (∀ j, plus (K j) = zero → ∀ b x, Subsingleton (S 0 b j x)) →
          ∀ (N : Bool → I → X → Type)
            [∀ b j x, AddCommGroup (N b j x)] [∀ b j x, Module L (N b j x)]
            (ζ : L)
            (deck : ∀ b j x, Module.End L (N b j x))
            (inj : ∀ b j x, S 1 b j x →ₗ[L] N b j x),
            ζ ≠ 1 →
            (∀ b j x, Function.Injective (inj b j x) ∧
              (∀ v, deck b j x v = v) ∧
              (∀ v, deck b j x (inj b j x v) = ζ • inj b j x v)) →
            ∀ (A : Type) [CommRing A]
              (I₀ : Type) (w : I₀ → Fin e → A) (η : I₀ → (Fin e → A) →ₗ[A] A)
              (U V : I₀ → I → Type)
              (g : ∀ i j, U i j → V i j),
              (∀ i, η i (w i) = 1) →
              (∀ i,
                let P := (Fin e → A) →ₗ[A] A
                (∃ h : P ≃ ({z : P // z (w i) = 0} × A), ∀ x, (h x).2 = x (w i) ∧
                  ((h x).1 : P) = x - (x (w i)) • η i) →
                ∀ j, Function.Bijective (g i j)) →
              (∀ j, (∀ i, Function.Bijective (g i j)) → ∀ b x, Subsingleton (S 2 b j x)) →
              ∀ (B : Type) (normal : I → B) (fourier : B → C)
                (per : Bool → C → Prop) (perN : Bool → B → Prop)
                (perI : Bool → I → Prop)
                (defect : ℤ → I → C),
                (∀ b W, (perN b W ↔ per b (fourier W))) →
                (∀ b (Y Z : C), CategoryTheory.Iso Y Z → per b Z → per b Y) →
                (∀ b j, perI b j → per b (defect ((e : ℤ)-1) j)) →
                (∀ j, CategoryTheory.Iso (fourier (normal j)) ((R 0).obj j)) →
                (∀ j, CategoryTheory.Iso ((R 3).obj j) (defect (((e : ℤ)+1)-2) j)) →
                (∀ j, plus (K j) = zero) ∧
                (∀ i b j x, Subsingleton (S i b j x)) ∧
                (∀ i, CategoryTheory.IsIso (a i)) ∧
                (∃ h : CategoryTheory.Iso (R 0) (R 3),
                  ∀ j, h.hom.app j = CategoryTheory.CategoryStruct.comp ((a 0).app j)
                    (CategoryTheory.CategoryStruct.comp ((a 1).app j) ((a 2).app j))) ∧
                ∀ b j, perI b j →
                  perN b (normal j) ∧ per b ((R 0).obj j) ∧ per b ((R 3).obj j)) := by
  classical
  intro e _
  constructor
  · intro R _ V P
    refine ⟨?_, ?_, ?_, fun w η hw => splitHyperplane w η hw, fun x d hx => splitFunctional x d hx⟩
    · rintro v w s a rfl
      rw [← mul_smul, mul_assoc, Units.inv_mul, mul_one]
    · intro v x h hx
      refine ⟨(h, ((h⁻¹ : Rˣ) : R) • v), ?_, ?_⟩
      · simp [← mul_smul, hx]
      · rintro ⟨t, w⟩ ⟨ht, _, ht'⟩
        change t = (h : R) at ht'
        change v = t • w at ht
        subst t
        refine Prod.ext rfl ?_
        change w = ((h⁻¹ : Rˣ) : R) • v
        rw [ht, ← mul_smul, Units.inv_mul, one_smul]
    · rintro _ w s x rfl hw
      simp [hw]
  intro I C _ _ R a X probe L _ _ _ _ S _ _ f l r detect hseq
  intro G Y Z O K p n plus minus star zero hpn hpm hms hz hK h₀
  intro N _ _ ζ deck inj hζ hdeck A _ I₀ w η U V g hw hg h₂
  intro B normal fourier per perN perI defect hN hiso hI hleft hright
  have hplus (j : I) : plus (K j) = zero := by rw [hpm, hms, ← hpn, hK, hz]
  have hS (i : Fin 3) (b : Bool) (j : I) (x : X) : Subsingleton (S i b j x) := by
    fin_cases i
    · exact h₀ j (hplus j) b x
    · obtain ⟨hinj, hd, he⟩ := hdeck b j x
      have null (v : S 1 b j x) : inj b j x v = 0 := by
        have ht : (ζ - 1) • inj b j x v = 0 := by
          rw [sub_smul, one_smul, ← he, hd, sub_self]
        exact (smul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hζ)
      exact ⟨fun u v => hinj ((null u).trans (null v).symm)⟩
    · exact h₂ j (fun i => hg i (splitHyperplane _ _ (hw i)) j) b x
  have ha (i : Fin 3) : IsIso (a i) := by
    have happ : ∀ j, IsIso ((a i).app j) := by
      intro j
      apply detect
      intro x
      obtain ⟨he, hl, hr⟩ := hseq i j x
      have hfalse := hS i false j x
      have htrue := hS i true j x
      have eq : ⇑(f i j x) = ⇑((probe x).map ((a i).app j)) := funext he
      rw [← eq]
      exact detectExact (f i j x) _ _ hl hr
    exact NatIso.isIso_of_isIso_app _
  let hax := ha
  let h : R 0 ≅ R 3 := asIso (a 0) ≪≫ (asIso (a 1) ≪≫ asIso (a 2))
  refine ⟨hplus, hS, ha, ⟨h, fun _ => rfl⟩, ?_⟩
  intro b j hj
  have ht : per b ((R 3).obj j) := by
    apply hiso b _ _ (hright j)
    rw [show (e : ℤ) + 1 - 2 = e - 1 by omega]
    exact hI b j hj
  have hs := hiso b _ _ (h.app j) ht
  exact ⟨(hN _ _).mpr (hiso b _ _ (hleft j) hs), hs, ht⟩
