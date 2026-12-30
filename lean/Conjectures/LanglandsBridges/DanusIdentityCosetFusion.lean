import Mathlib

theorem Conjectures.LanglandsBridges.DanusIdentityCosetFusion : (by
  classical
  exact
    ∀ (k G V I J : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      (H : Subgroup G) (u : I → J) (ρ : Representation k (I → ↥H) V)
      (U : Submodule k ((I → G) → V)) (W : Submodule k ((J → G) → V)),
      let d := fun x : J → G => fun i => x (u i)
      let p := fun f : (I → G) → V => fun x => if ∀ i, x i ∈ H then f x else 0
      let q := fun f : (J → G) → V => fun x => if ∀ j, x j ∈ H then f x else 0
      (∀ f, f ∈ U ↔ p f = f ∧ ∀ (h : I → ↥H) (x : I → G),
        f (fun i => (h i).val * x i) = ρ h (f x)) →
      (∀ f, f ∈ W ↔ q f = f ∧ ∀ (h : J → ↥H) (x : J → G),
        f (fun j => (h j).val * x j) = ρ (fun i => h (u i)) (f x)) →
      (∀ f, q (f ∘ d) = q ((p f) ∘ d)) ∧
      ∃ e : U ≃ₗ[k] W, ∀ f, (e f).val = q (f.val ∘ d)) := by
  classical
  intro k G V I J _ _ _ _ H u ρ U W d p q hU hW
  have aux (A : Type) (r : (A → ↥H) → Module.End k V)
      (h1 : ∀ x, r 1 x = x) (hm : ∀ h j x, r (h*j) x = r h (r j x))
      (L : Submodule k ((A → G) → V))
      (h : ∀ f, f ∈ L ↔ (fun x => if ∀ i, x i ∈ H then f x else 0) = f ∧
        ∀ (z : A → ↥H) (x : A → G), f (fun i => (z i).val * x i) = r z (f x)) :
      ∃ e : L ≃ₗ[k] V, (∀ f, e f = f.val 1) ∧
        ∀ (f : L) (x : A → G), f.val x = if hx : ∀ i, x i ∈ H then r (fun i => ⟨x i,hx i⟩) (e f) else 0 := by
    let E : L →ₗ[k] V := (LinearMap.proj 1).domRestrict L
    have eq (f : L) (x : A → G) : f.val x = if hx : ∀ i, x i ∈ H then r (fun i => ⟨x i,hx i⟩) (E f) else 0 := by
      obtain ⟨hf,hh⟩ := (h _).mp f.property
      split
      · rename_i hx
        have hu := hh (fun i => ⟨x i,hx i⟩) 1
        simp at hu
        exact hu
      · rename_i hx
        simpa [hx] using congrFun hf.symm x
    have hi : Function.Injective E := by
      intro f g he
      apply Subtype.ext
      funext x
      rw [eq f x,eq g x,he]
    have hs : Function.Surjective E := by
      intro v
      let f := fun x : A → G => if hx : ∀ i, x i ∈ H then r (fun i => ⟨x i,hx i⟩) v else 0
      have hf : f ∈ L := by
        rw [h]
        constructor
        · funext x
          by_cases hx : ∀ i, x i ∈ H <;> simp [f,hx]
        · intro z x
          by_cases hx : ∀ i, x i ∈ H
          · have hy : ∀ i, (z i).val * x i ∈ H := fun i => H.mul_mem (z i).property (hx i)
            dsimp only [f]
            rw [dif_pos hy,dif_pos hx]
            exact hm z (fun i => ⟨x i,hx i⟩) v
          · have hy : ¬ ∀ i, (z i).val * x i ∈ H := by
              intro hy
              apply hx
              intro i
              simpa using H.mul_mem (H.inv_mem (z i).property) (hy i)
            simp [f,hy,hx]
      refine ⟨⟨f,hf⟩,?_⟩
      change f 1 = v
      dsimp only [f]
      rw [dif_pos (show ∀ i : A, (1 : A → G) i ∈ H from fun _ => H.one_mem)]
      exact h1 v
    exact ⟨LinearEquiv.ofBijective E ⟨hi,hs⟩,fun _ => rfl,eq⟩
  obtain ⟨e,he,ef⟩ := aux I ρ (by simp) (by intros; simp [map_mul]) U hU
  obtain ⟨b,hb,bf⟩ := aux J (fun z => ρ (fun i => z (u i))) (by intro x; change ρ 1 x = x; simp)
    (by intro h j x; rw [← mul_apply_eq_comp,← map_mul]; rfl) W hW
  constructor
  · intro f
    funext x
    by_cases hx : ∀ j, x j ∈ H
    · have hi : ∀ i, d x i ∈ H := fun i => hx (u i)
      simp [p,q,hx,hi]
    · simp [q,hx]
  · refine ⟨e.trans b.symm,?_⟩
    intro f
    funext x
    rw [bf,LinearEquiv.trans_apply,b.apply_symm_apply]
    by_cases hx : ∀ j, x j ∈ H
    · have hi : ∀ i, d x i ∈ H := fun i => hx (u i)
      dsimp only [q,Function.comp_apply]
      rw [dif_pos hx,if_pos hx,ef,dif_pos hi]
    · simp [q,hx]
