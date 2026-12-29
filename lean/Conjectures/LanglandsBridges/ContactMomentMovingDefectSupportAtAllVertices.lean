import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Iso
import Mathlib.Tactic.Ring
open CategoryTheory

theorem Conjectures.LanglandsBridges.ContactMomentMovingDefectSupportAtAllVertices : (by
  classical
  exact
    ∀ (R X U I A V : Type) [CommRing R] [Fintype U] [Fintype I] [Fintype A]
      [AddCommGroup V] [Module R V]
      (b6 bSum rho : X → R) (s u : X → U → R)
      (v D : X → I → V) (j q : X → I → R) (moment : V → A → R),
      let J := Option U ⊕ (I × Option A)
      let a := fun x : X => Sum.elim
        (fun h : Option U => h.elim (rho x ^ 2) (fun l => s x l - rho x * u x l))
        (fun p : I × Option A => p.2.elim (j x p.1 - rho x * q x p.1)
          (moment (v x p.1 - rho x • D x p.1)))
      let F := fun (x : X) (z : J → R) =>
        b6 x + rho x * bSum x + ∑ h : J, a x h * z h
      let sub := fun (x : X) (h : J) (z : J → R) => Function.update z h (F x z)
      let back := fun (x : X) (h : J) (d : R) (z : J → R) =>
        Function.update z h (d * (z h - F x (Function.update z h 0)))
      let chart := fun (x : X) (h : J) (d : R) =>
        a x h * d = 1 ∧ Function.LeftInverse (back x h d) (sub x h) ∧
        Function.RightInverse (back x h d) (sub x h) ∧
        (∀ z, (F x z = 0 ↔ sub x h z h = 0)) ∧
        (∀ z l, (l ≠ h → sub x h z l = z l ∧ back x h d z l = z l))
      (∀ x h d, (a x h * d = 1 → chart x h d)) ∧
      ((∀ t : R, (t ≠ 0 → ∃ d : R, t*d = 1)) →
        ∀ (C : Type) [CategoryTheory.Category C]
          (P Q : X → C) (sp : ∀ x, Quiver.Hom (P x) (Q x))
          (B N : X → (J → R) → C)
          (cut : ∀ x z, Quiver.Hom (B x z) (N x z)),
          (∀ x, CategoryTheory.IsIso (sp x)) →
          (∀ x z h d, (F x z = 0 → chart x h d →
            ∃ (f : CategoryTheory.Iso (B x z) (P x))
              (g : CategoryTheory.Iso (N x z) (Q x)),
              CategoryTheory.CategoryStruct.comp (cut x z) g.hom =
                CategoryTheory.CategoryStruct.comp f.hom (sp x))) →
          ∀ x z, (F x z = 0 → ¬ CategoryTheory.IsIso (cut x z) →
            rho x = 0 ∧ s x = 0 ∧ b6 x = 0 ∧
              ∀ i, j x i = 0 ∧ moment (v x i) = 0))) := by
  classical
  intro R X U I A V _ _ _ _ _ _ b6 bSum rho s u v D j q moment J a F sub back chart
  have charts (x h d) (hd : a x h * d = 1) : chart x h d := by
    have eval (z : J → R) (t : R) :
        F x (Function.update z h t) = F x z - a x h * z h + a x h * t := by
      have rest : (∑ l ∈ Finset.univ.erase h, a x l * Function.update z h t l) =
          ∑ l ∈ Finset.univ.erase h, a x l * z l := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
      dsimp only [F]
      rw [← Finset.sum_erase_add _ (fun l => a x l * Function.update z h t l)
           (Finset.mem_univ h), rest, Function.update_self,
           ← Finset.sum_erase_add _ (fun l => a x l * z l) (Finset.mem_univ h)]
      ring
    refine ⟨hd, ?_, ?_, ?_, ?_⟩
    · intro z
      funext l
      by_cases hl : l = h
      · subst l
        dsimp only [back, sub]
        rw [Function.update_self, Function.update_self, Function.update_idem, eval]
        calc
          _ = (a x h * d) * z h := by ring
          _ = _ := by rw [hd, one_mul]
      · simp [back, sub, Function.update_of_ne hl]
    · intro z
      funext l
      by_cases hl : l = h
      · subst l
        dsimp only [back, sub]
        rw [Function.update_self, eval, ← mul_assoc (a x h) d, hd, one_mul, eval]
        ring
      · simp [back, sub, Function.update_of_ne hl]
    · simp [sub]
    · intro z l hl
      simp [sub, back, Function.update_of_ne hl]
  refine ⟨charts, ?_⟩
  intro unit C _ P Q sp B N cut hs compare x z hf bad
  have van (h : J) : a x h = 0 := by
    by_contra hn
    obtain ⟨d, hd⟩ := unit _ hn
    obtain ⟨f, g, he⟩ := compare x z h d hf (charts _ _ _ hd)
    change cut x z ≫ g.hom = f.hom ≫ sp x at he
    have : IsIso (sp x) := hs x
    apply bad
    have eq : cut x z = f.hom ≫ sp x ≫ g.inv := by
      rw [← Category.assoc, ← he, Category.assoc, g.hom_inv_id, Category.comp_id]
    rw [eq]
    infer_instance
  have hr : rho x = 0 := by
    have h : rho x ^ 2 = 0 := van (.inl none)
    by_contra hn
    obtain ⟨d, hd⟩ := unit _ hn
    apply hn
    calc
      rho x = rho x * (rho x * d) := by rw [hd, mul_one]
      _ = 0 := by rw [← mul_assoc, ← pow_two, h, zero_mul]
  refine ⟨hr, ?_, ?_, ?_⟩
  · funext l
    have he : s x l - rho x * u x l = 0 := van (.inl (some l))
    simpa [hr] using he
  · simpa [F, van, hr] using hf
  · intro i
    constructor
    · have he : j x i - rho x * q x i = 0 := van (.inr (i, none))
      simpa [hr] using he
    · funext l
      have he : moment (v x i - rho x • D x i) l = 0 := van (.inr (i, some l))
      simpa [hr] using he
