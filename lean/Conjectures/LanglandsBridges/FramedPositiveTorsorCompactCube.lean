import Mathlib

theorem Conjectures.LanglandsBridges.FramedPositiveTorsorCompactCube : (by
  classical
  exact
    ∀ (d : ℕ) (n : Fin d → ℕ) (R : Type) [CommRing R]
      (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)],
      let X := (i : Fin d) → G i
      let A := (i : Fin d) → Fin (n i) → R
      let Y := (i : Fin d) → G i × (Fin (n i) → R)
      let pad := fun z : A => fun i => ((0 : G i), z i)
      let scale := fun (t : R) (z : A) (i : Fin d) => t ^ (i.val+1) • z i
      let dil := fun (t : R) (y : Y) (i : Fin d) => t ^ (i.val+1) • y i
      let sg := fun (t : R) (g : X) (i : Fin d) => t ^ (i.val+1) • g i
      ∀ (act : X → Y → Y) (mul : X → X → X) (inv : X → X)
        (lower : X → A → Y),
        (∀ y, act 0 y = y) →
        (∀ x y z, act x (act y z) = act (mul x y) z) →
        (∀ x, mul (inv x) x = 0 ∧ mul x (inv x) = 0) →
        (∀ t x y, act (sg t x) (dil t y) = dil t (act x y)) →
        (∀ x z i, act x (pad z) i = (x i,z i) + lower x z i) →
        (∀ x x' z z' i, ((∀ j, (j < i → x j = x' j ∧ z j = z' j)) →
          lower x z i = lower x' z' i)) →
        (∃ e : (X × A) ≃ Y,
          (∀ x z, e (x,z) = act x (pad z)) ∧
          (∀ t y, (e.symm (dil t y)).2 = scale t (e.symm y).2) ∧
          (∀ y z, ((e.symm y).2 = (e.symm z).2 ↔ ∃! x : X, act x y = z))) ∧
        ∀ (B C : Type 1) [CategoryTheory.Category.{0} B] [CategoryTheory.Category.{0} C]
          (W : B → C) (step : B → B) (sh tw : ℤ → C → C) (L : ℕ → B) (u r : ℕ),
          let iso := fun a b : C => Nonempty (CategoryTheory.Iso a b)
          (∀ a b, (Nonempty (CategoryTheory.Iso a b) → iso (W a) (W b))) →
          (∀ i a b, (iso a b → iso (sh i a) (sh i b) ∧ iso (tw i a) (tw i b))) →
          (∀ a, iso (sh 0 a) a ∧ iso (tw 0 a) a) →
          (∀ i j a, iso (sh i (sh j a)) (sh (i+j) a) ∧
            iso (tw i (tw j a)) (tw (i+j) a) ∧
            iso (sh i (tw j a)) (tw j (sh i a))) →
          (∀ a, iso (W (step a)) (tw (-1) (sh (-2) (W a)))) →
          (∀ j : ℕ, (j < u → Nonempty (CategoryTheory.Iso (L (j+1)) (step (L j))))) →
          iso (sh (-(r : ℤ)) (W (L 0)))
            (tw (u : ℤ) (sh (2 * (u : ℤ) - (r : ℤ)) (W (L u))))) := by
  classical
  intro d n R _ G _ _ X A Y pad scale dil sg act mul inv lower h0 hmul hinv hd htri hl
  constructor
  · let f : X × A → Y := fun w => act w.1 (pad w.2)
    have inj : Function.Injective f := by
      rintro ⟨x,z⟩ ⟨u,w⟩ hh
      change act x (pad z) = act u (pad w) at hh
      have e (i : Fin d) : x i = u i ∧ z i = w i := by
        induction i using WellFoundedLT.induction with
        | ind i ih =>
          have he := congrFun hh i
          rw [htri,htri,hl x u z w i ih] at he
          exact Prod.mk.inj (add_right_cancel he)
      exact Prod.ext (funext fun i => (e i).1) (funext fun i => (e i).2)
    have sur : Function.Surjective f := by
      intro y
      have partials : ∀ k : ℕ, k ≤ d → ∃ x z, ∀ i : Fin d, i.val < k → act x (pad z) i = y i := by
        intro k
        induction k with
        | zero => exact fun _ => ⟨0,0,fun i hi => by omega⟩
        | succ k ih =>
          intro hk
          obtain ⟨x,z,old⟩ := ih (by omega)
          let i : Fin d := ⟨k,hk⟩
          let a := y i - lower x z i
          let u : X := Function.update x i a.1
          let w : A := Function.update z i a.2
          have pre j (hj : j < i) : u j = x j ∧ w j = z j := by
            simp [u,w,ne_of_lt hj]
          refine ⟨u,w,?_⟩
          intro j hj
          have lt : j ≤ i := Fin.le_def.mpr (Nat.le_of_lt_succ hj)
          rw [htri,hl u x w z j (fun p hp => pre p (lt_of_lt_of_le hp lt))]
          rcases lt.eq_or_lt with rfl|hj'
          · simp only [u,w,Function.update_self]
            exact sub_add_cancel _ _
          rw [(pre j hj').1,(pre j hj').2,← htri]
          exact old j hj'
      obtain ⟨x,z,h⟩ := partials d le_rfl
      exact ⟨(x,z),funext fun i => h i i.isLt⟩
    let e := Equiv.ofBijective f ⟨inj,sur⟩
    have ap (x z) : e (x,z) = act x (pad z) := rfl
    have normal (x z) : e.symm (act x (pad z)) = (x,z) := e.symm_apply_apply (x,z)
    refine ⟨e,ap,?_,?_⟩
    · intro t y
      obtain ⟨⟨x,z⟩,rfl⟩ := e.surjective y
      rw [e.symm_apply_apply,ap,← hd]
      have ep : dil t (pad z) = pad (scale t z) := by
        funext i
        simp [dil,pad,scale,Prod.smul_mk]
      rw [ep,normal]
    · intro y z
      obtain ⟨⟨x,v⟩,rfl⟩ := e.surjective y
      obtain ⟨⟨w,b⟩,rfl⟩ := e.surjective z
      rw [e.symm_apply_apply,e.symm_apply_apply,ap,ap]
      change v = b ↔ _
      constructor
      · rintro rfl
        refine ⟨mul w (inv x),?_,?_⟩
        · change act (mul w (inv x)) (act x (pad v)) = act w (pad v)
          rw [← hmul,hmul (inv x),(hinv x).1,h0]
        · intro a ha
          have ea : mul a x = w := (Prod.mk.inj (inj (show f (mul a x,v) = f (w,v) by
            change act (mul a x) (pad v) = act w (pad v)
            rwa [← hmul]))).1
          have ee : act (mul w (inv x)) (pad v) = act a (pad v) := by
            rw [← ea,← hmul,← hmul,hmul x,(hinv x).2,h0]
          exact (Prod.mk.inj (inj (show f (a,v) = f (mul w (inv x),v) from ee.symm))).1
      · rintro ⟨a,ha,_⟩
        rw [hmul] at ha
        exact (Prod.mk.inj (inj (show f (mul a x,v) = f (w,b) from ha))).2
  · intro B C _ _ W step sh tw L u r iso mapw compat hz cmp adv stepL
    have tr {a b c : C} : iso a b → iso b c → iso a c := by
      rintro ⟨i⟩ ⟨j⟩; exact ⟨i.trans j⟩
    have sym {a b : C} : iso a b → iso b a := by
      rintro ⟨i⟩; exact ⟨i.symm⟩
    let D := fun i : ℕ => tw (i : ℤ) (sh (2*(i : ℤ) - r) (W (L i)))
    have go : ∀ i, i ≤ u → iso (D i) (sh (-(r : ℤ)) (W (L 0))) := by
      intro i
      induction i with
      | zero =>
        simp only [D,Nat.cast_zero,mul_zero,zero_sub]
        exact fun _ => (hz _).2
      | succ i ih =>
        intro hi
        let m : ℤ := 2*((i+1 : ℕ) : ℤ) - r
        have h := tr (mapw _ _ (stepL i hi)) (adv (L i))
        have h1 := tr (compat m _ _ h).1 (cmp m (-1) (sh (-2) (W (L i)))).2.2
        have h2 := tr h1 (compat (-1) _ _ (cmp m (-2) (W (L i))).1).2
        have h3 := tr (compat ((i+1 : ℕ) : ℤ) _ _ h2).2
          (cmp ((i+1 : ℕ) : ℤ) (-1) (sh (m + -2) (W (L i)))).2.1
        rw [show ((i+1 : ℕ) : ℤ) + -1 = i by omega,
            show m + -2 = 2*(i : ℤ) - r by dsimp [m]; omega] at h3
        exact tr h3 (ih (by omega))
    exact sym (go u le_rfl)
