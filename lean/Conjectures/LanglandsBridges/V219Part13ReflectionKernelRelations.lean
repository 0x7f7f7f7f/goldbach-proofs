import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.V219Part13ReflectionKernelRelations : (by
  classical
  exact
    ∀ (I X : Type) [AddCommGroup X] [IsAddTorsionFree X]
      (s : Equiv.Perm I) (w : I → X) (h : X →+ ℤ)
      (b : X →+ ℤ) (r : X) (J : Type) (p : I → J),
      b r = -1 → h r = 2 → (∃ i, h (w i) = 1) →
      (∀ i, w (s i) = w i - h (w i) • r) →
      (∀ i, p (s i) = p i) → (∀ i j, p i = p j → i = j ∨ s i = j) →
      let wt := fun m : I →₀ ℤ => m.sum (fun i n => n • w i)
      let div := fun m : I →₀ ℤ => m.sum (fun i n => Finsupp.single (p i) n)
      ∀ m, ((2 • wt m = h (wt m) • r) ↔
        (∃ m' : I →₀ ℤ, wt m' = 0 ∧ div m' = div m))) := by
  classical
  intro I X _ _ s w h b r J p br hr ei sw ps split wt div m
  let W := Finsupp.linearCombination ℤ w
  let D := Finsupp.linearCombination ℤ (fun i => Finsupp.single (p i) (1:ℤ))
  have ew (v : I →₀ ℤ) : W v = wt v := rfl
  have ed (v : I →₀ ℤ) : D v = div v := by
    simp [D,Finsupp.linearCombination_apply,div]
  constructor
  · intro e
    have a := congrArg b e
    rw [two_nsmul,map_add,map_zsmul,br,smul_eq_mul] at a
    let c := -b (wt m)
    have hc : h (wt m) = c + c := by unfold c;omega
    have eq : wt m = c • r := by
      apply eq_of_nsmul_eq_nsmul_of_addCommute (show (2:ℕ) ≠ 0 by decide) (AddCommute.all _ _)
      rw [e,hc,add_smul,two_nsmul]
    obtain ⟨i,hi⟩ := ei
    let u := Finsupp.single i c - Finsupp.single (s i) c
    refine ⟨m-u,?_,?_⟩
    · rw [←ew,map_sub,ew,eq]
      simp only [u,map_sub,W,Finsupp.linearCombination_single,sw,hi,one_smul,smul_sub]
      abel
    · rw [←ed,←ed,map_sub]
      simp [u,D,ps]
  · rintro ⟨v,hv,hd⟩
    let Φ : X →ₗ[ℤ] X :=
      { toFun := fun x => (2:ℕ) • x - h x • r
        map_add' := by intros;rw [map_add,add_smul,smul_add];abel
        map_smul' := by intros;simp [smul_sub,smul_smul,smul_comm (2:ℕ)] }
    have same (i j) (e : p i = p j) : Φ (w i) = Φ (w j) := by
      rcases split i j e with rfl|rfl
      · rfl
      · change (2:ℕ) • w i - h (w i) • r = (2:ℕ) • w (s i) - h (w (s i)) • r
        rw [sw,map_sub,map_zsmul,hr,smul_eq_mul,show h (w i) - h (w i)*2 = -h (w i) by ring,neg_smul,two_nsmul,two_nsmul]
        abel
    let f := fun j => if e : ∃ i, p i = j then Φ (w e.choose) else 0
    have ef (i) : f (p i) = Φ (w i) := by
      have a : ∃ j, p j = p i := ⟨i,rfl⟩
      rw [show f (p i) = Φ (w a.choose) by simp only [f,dif_pos a]]
      exact same _ _ a.choose_spec
    have fac : Φ.comp W = (Finsupp.linearCombination ℤ f).comp D := by
      apply Finsupp.lhom_ext
      intro i a
      simp [D,W,ef]
    apply sub_eq_zero.mp
    change Φ (wt m) = 0
    rw [←ew,←LinearMap.comp_apply,fac,LinearMap.comp_apply,ed,←hd,←ed,←LinearMap.comp_apply,←fac,
      LinearMap.comp_apply,ew,hv,map_zero]
