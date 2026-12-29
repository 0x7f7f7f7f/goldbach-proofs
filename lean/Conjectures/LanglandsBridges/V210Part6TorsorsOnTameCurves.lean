import Mathlib

namespace TameCurves

/-- In an exact tower with zero base and zero edge terms each level vanishes. -/
theorem tower_zero (H B : ℕ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, AddCommGroup (B n)]
    (step : ∀ n, H (n+1) →+ H n) (edge : ∀ n, B n →+ H (n+1))
    (h0 : Subsingleton (H 0)) (hb : ∀ n, Subsingleton (B n))
    (he : ∀ n, Function.Exact (edge n) (step n)) :
    ∀ n, ∀ x : H n, x = 0 := by
  intro n
  induction n with
  | zero => exact fun x => h0.elim x _
  | succ n ih =>
    intro x
    obtain ⟨b, rfl⟩ := (he n x).mp (ih (step n x))
    rw [(hb n).elim b 0, map_zero]

end TameCurves

theorem Conjectures.LanglandsBridges.V210Part6TorsorsOnTameCurves : (by
  classical
  exact
    (∀ (U : Type 1) [CategoryTheory.Category.{0} U]
      (t : U) (toTop : ∀ u : U, Quiver.Hom u t)
      (F : U → Type 1)
      (res : ∀ u v : U, Quiver.Hom u v → F v → F u),
      (∀ u f, f = toTop u) →
      (∀ u x, res u u (CategoryTheory.CategoryStruct.id u) x = x) →
      (∀ u v w f g x, res u v f (res v w g x) =
        res u w (CategoryTheory.CategoryStruct.comp f g) x) →
      let Sec := {a : (∀ u, F u) // ∀ u v f, res u v f (a v) = a u}
      Function.Bijective (fun a : Sec => a.val t)) ∧
    (∀ (C₁ C₂ : Type)
      [AddCommGroup C₁] [AddCommGroup C₂]
      (d : C₁ →+ C₂)
      (I : Type) (H B : I → ℕ → Type)
      [∀ i n, AddCommGroup (H i n)] [∀ i n, AddCommGroup (B i n)]
      (step : ∀ i n, H i (n+1) →+ H i n)
      (edge : ∀ i n, B i n →+ H i (n+1))
      (read : ∀ i n, C₂ →+ H i n),
      (∀ i, Subsingleton (H i 0)) →
      (∀ i n, Subsingleton (B i n)) →
      (∀ i n, Function.Exact (edge i n) (step i n)) →
      (∀ c, (∀ i n, read i n c = 0) → c ∈ AddMonoidHom.range d) →
      Function.Surjective d ∧
      ∀ (L : Type) [Nonempty L] (defect : L → C₂) (adjust : L → C₁ → L),
        (∀ l b, defect (adjust l b) = defect l + d b) →
        ∃ l, defect l = 0) ∧
    ∀ (A C₀ C₁ C₂ T : Type) [CommRing A]
      [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁]
      [AddCommGroup C₂] [Module A C₂] [AddCommGroup T] [Module A T]
      (l r : C₀ →ₗ[A] C₁) (p q s : C₁ →ₗ[A] C₂),
      let d := l - r
      let e := p - q + s
      ∀ (h : ∀ a, e (d a) = 0)
        (glue : LinearMap.ker e →ₗ[A] T),
        let b := d.codRestrict (LinearMap.ker e) h
        Function.Surjective glue →
        (∀ x y, (glue x = glue y ↔ ∃ a, x.val + r a = l a + y.val)) →
        ∃ iso : (↥(LinearMap.ker e) ⧸ LinearMap.range b) ≃ₗ[A] T,
          ∀ x, iso (Submodule.Quotient.mk x) = glue x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U _ t toTop F res unique identity compose Sec
    constructor
    · intro a b h
      apply Subtype.ext
      funext u
      exact (a.property u t (toTop u)).symm.trans
        ((congrArg (res u t (toTop u)) h).trans (b.property u t (toTop u)))
    · intro x
      refine ⟨⟨fun u => res u t (toTop u) x, ?_⟩, ?_⟩
      · intro u v f
        rw [compose, unique u (CategoryTheory.CategoryStruct.comp f (toTop v))]
      · change res t t (toTop t) x = x
        rw [← unique t (CategoryTheory.CategoryStruct.id t), identity]
  · intro C₁ C₂ _ _ d I H B _ _ step edge read h0 hb he detect
    have hd : Function.Surjective d := by
      intro c
      apply detect
      intro i n
      exact TameCurves.tower_zero (H i) (B i) (step i) (edge i) (h0 i) (hb i) (he i) n _
    refine ⟨hd, ?_⟩
    intro L hL defect adjust h
    obtain ⟨l⟩ := hL
    obtain ⟨b, hb⟩ := hd (-defect l)
    exact ⟨adjust l b, by rw [h, hb, add_neg_cancel]⟩
  · intro A C₀ C₁ C₂ T _ _ _ _ _ _ _ _ _ l r p q s d e h glue b onto fibers
    have ex : Function.Exact b glue := by
      intro x
      rw [← map_zero glue, fibers]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a, Subtype.ext ?_⟩
        change l a - r a = x.val
        rw [sub_eq_iff_eq_add]
        simpa using ha.symm
      · rintro ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        change (l a - r a) + r a = l a + 0
        rw [sub_add_cancel, add_zero]
    exact ⟨ex.linearEquivOfSurjective onto, fun _ => rfl⟩
