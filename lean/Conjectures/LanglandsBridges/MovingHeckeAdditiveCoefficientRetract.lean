import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.MovingHeckeAdditiveCoefficientRetract : (by
  classical
  exact
    ∀ (k Γ P I C D : Type) [Field k] [CharZero k] [Group Γ]
      [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D]
      (Δ : CategoryTheory.Functor C D) [CategoryTheory.Functor.Additive Δ]
      (F : P → C) (act dual : P → I → P) (rank : P → I → ℕ)
      (n : I → ℕ),
      let M := fun i => Matrix (Fin (n i)) (Fin (n i)) k
      let H : C → C → Type := fun U V => Quiver.Hom U V
      let c : {A B L : C} → H A B → H B L → H A L :=
        fun {A B L} f g => CategoryTheory.CategoryStruct.comp f g
      let van := fun p => CategoryTheory.CategoryStruct.id (Δ.obj (F p)) = 0
      ∀ (ρ : ∀ i, Γ →* M i)
        (V : I → Bool → Type) [∀ i b, AddCommGroup (V i b)] [∀ i b, Module k (V i b)]
        (R : ∀ i b, Γ →* Module.End k (V i b))
        (e : ∀ i, V i false ≃ₗ[k] k) (u : ∀ i, V i true ≃ₗ[k] M i),
        let inter := fun {i : I} {b d : Bool} (f : V i b →ₗ[k] V i d) =>
          ∀ g x, f (R i b g x) = R i d g (f x)
        let Y := fun (p : P) (i : I) (b : Bool) => if b then F (act (dual p i) i) else F p
        ∀ T : ∀ p i b d, (V i b →ₗ[k] V i d) → H (Y p i b) (Y p i d),
          (∀ i g x, R i false g x = x) →
          (∀ i g x, u i (R i true g x) = ρ i g * u i x * ρ i (g⁻¹)) →
          (∀ p i b, T p i b b LinearMap.id = CategoryTheory.CategoryStruct.id (Y p i b)) →
          (∀ p i b d a (f : V i b →ₗ[k] V i d) (g : V i d →ₗ[k] V i a),
            (inter f → inter g →
              T p i b a (g.comp f) = c (T p i b d f) (T p i d a g))) →
          (∀ p, ∃ i, 0 < n i ∧ 0 < rank (dual p i) i) →
          (∀ i, (0 < n i →
            ∃ (f : V i false →ₗ[k] V i true) (g : V i true →ₗ[k] V i false),
              inter f ∧ inter g ∧ g.comp f = LinearMap.id ∧
              (∀ x, u i (f x) = e i x • (1 : M i)) ∧
              (∀ y, e i (g y) = Matrix.trace (u i y) / (n i : k)))) ∧
          (∀ p, ∃ i, 0 < rank (dual p i) i ∧
            ∃ (a : H (F p) (F (act (dual p i) i))) (b : H (F (act (dual p i) i)) (F p)),
              c a b = CategoryTheory.CategoryStruct.id (F p)) ∧
          ((∀ q i, (0 < rank q i → van (act q i))) → ∀ p, van p)) := by
  classical
  intro k Γ P I C D _ _ _ _ _ _ _ Δ _ F act dual rank n M H c van ρ V _ _ R e u inter Y T rf rt ti tc pos
  have sectionPair : ∀ i, 0 < n i →
      ∃ (f : V i false →ₗ[k] V i true) (g : V i true →ₗ[k] V i false),
        inter f ∧ inter g ∧ g.comp f = LinearMap.id ∧
        (∀ x, u i (f x) = e i x • (1 : M i)) ∧
        (∀ y, e i (g y) = Matrix.trace (u i y) / (n i : k)) := by
    intro i hi
    let f := (u i).symm.toLinearMap.comp ((e i).toLinearMap.smulRight (1 : M i))
    let g : V i true →ₗ[k] V i false :=
      { toFun := fun y => (e i).symm (Matrix.trace (u i y) / (n i : k))
        map_add' := by intros; rw [map_add, Matrix.trace_add, add_div, map_add]
        map_smul' := by intros; rw [map_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, ← smul_eq_mul, map_smul]; rfl }
    have hf (x) : u i (f x) = e i x • (1 : M i) := by simp [f]
    have hg (y) : e i (g y) = Matrix.trace (u i y) / (n i : k) := by simp [g]
    refine ⟨f,g,?_,?_,?_,hf,hg⟩
    · intro a x
      apply (u i).injective
      rw [rf,rt,hf,Matrix.mul_smul,Matrix.smul_mul,mul_one,←map_mul,mul_inv_cancel,map_one]
    · intro a x
      apply (e i).injective
      rw [rf,hg,hg,rt,Matrix.trace_mul_comm,←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]
    · apply LinearMap.ext
      intro x
      apply (e i).injective
      rw [LinearMap.comp_apply,hg,hf,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
        smul_eq_mul,mul_div_cancel_right₀ _ (by exact_mod_cast hi.ne'),LinearMap.id_apply]
  have split : ∀ p, ∃ i, 0 < rank (dual p i) i ∧
      ∃ (a : H (F p) (F (act (dual p i) i))) (b : H (F (act (dual p i) i)) (F p)),
        c a b = CategoryTheory.CategoryStruct.id (F p) := by
    intro p
    obtain ⟨i,hn,hi⟩ := pos p
    obtain ⟨f,g,hf,hg,hid,-,-⟩ := sectionPair i hn
    refine ⟨i,hi,T p i false true f,T p i true false g,?_⟩
    have h := tc p i false true false f g hf hg
    rw [hid,ti] at h
    exact h.symm
  refine ⟨sectionPair,split,?_⟩
  intro h p
  obtain ⟨i,hi,a,b,he⟩ := split p
  have hz := h _ i hi
  unfold van at *
  have ha : Δ.map a = 0 := by
    rw [←CategoryTheory.Category.comp_id (Δ.map a),hz,CategoryTheory.Limits.comp_zero]
  unfold c at he
  have he' := congrArg (fun f => Δ.map f) he
  simpa [ha] using he'.symm
