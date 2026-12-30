import Mathlib

theorem Conjectures.LanglandsBridges.DanusDilatationIntegralLift : (by
  classical
  exact
    ∀ (A B D E I : Type) [CommRing A] [CommRing B] [CommRing D] [CommRing E]
      [Algebra A D] (f : A →+* B) (j : B →+* E) (g : D →+* E)
      (z : A) (n : ℕ) (a : I → A) (x : I → D),
      Function.Injective j → IsUnit (j (f z)) →
      (∀ u, g (algebraMap A D u) = j (f u)) →
      (∀ i, algebraMap A D (z^n) * x i = algebraMap A D (a i)) →
      Algebra.adjoin A (Set.range x) = ⊤ →
      ((∀ i, f z ^ n ∣ f (a i)) ↔
        (∃! h : D →+* B, j.comp h = g ∧ ∀ u, h (algebraMap A D u) = f u))) := by
  classical
  intro A B D E I _ _ _ _ _ f j g z n a x hj hz hb hr gen
  constructor
  · intro hd
    have lift (d : D) : ∃ b : B, j b = g d := by
      have mem : d ∈ Algebra.adjoin A (Set.range x) := by rw [gen]; trivial
      induction mem using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        obtain ⟨b,eq⟩ := hd i
        refine ⟨b,(hz.pow n).mul_left_cancel ?_⟩
        have h := congrArg g (hr i)
        rw [map_mul,hb,hb,map_pow,map_pow,eq,map_mul,map_pow] at h
        exact h.symm
      | algebraMap u => exact ⟨f u,(hb u).symm⟩
      | add _ _ _ _ hx hy =>
        obtain ⟨b,eb⟩ := hx
        obtain ⟨c,ec⟩ := hy
        exact ⟨b+c,by rw [map_add,eb,ec,map_add]⟩
      | mul _ _ _ _ hx hy =>
        obtain ⟨b,eb⟩ := hx
        obtain ⟨c,ec⟩ := hy
        exact ⟨b*c,by rw [map_mul,eb,ec,map_mul]⟩
    choose F hF using lift
    let l : D →+* B :=
      { toFun := F
        map_zero' := hj (by rw [hF,map_zero,map_zero])
        map_one' := hj (by rw [hF,map_one,map_one])
        map_add' := fun u v => hj (by rw [hF,map_add,map_add,hF,hF])
        map_mul' := fun u v => hj (by rw [hF,map_mul,map_mul,hF,hF]) }
    refine ⟨l,⟨RingHom.ext hF,fun u => hj ((hF _).trans (hb u))⟩,?_⟩
    intro h eh
    exact RingHom.ext fun d => hj ((DFunLike.congr_fun eh.1 d).trans (hF d).symm)
  · rintro ⟨h,⟨_,he⟩,_⟩ i
    refine ⟨h (x i),?_⟩
    have t := congrArg h (hr i)
    rw [map_mul,he,he,map_pow] at t
    exact t.symm
