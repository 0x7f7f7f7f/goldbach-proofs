import Mathlib

theorem Conjectures.LanglandsBridges.TriangularLaurentRepresentatives : (
by
  classical
  exact
    ∀ (R G : Type*) [CommRing R] [Group G] (n : ℕ)
      (c : G ≃ (Fin n → LaurentSeries R)) (b : Fin n → ℤ),
      c 1 = 0 →
      (∀ (i : Fin n) (x y z : G),
        (∀ j : Fin n, j < i → c y j = c z j) →
        c (x * y) i - c y i = c (x * z) i - c z i) →
      let H := fun x : G => ∀ (i : Fin n) (k : ℤ), k < b i → (c x i).coeff k = 0
      let L := fun x : G => ∀ (i : Fin n) (k : ℤ), b i ≤ k → (c x i).coeff k = 0
      (∀ x y : G, H x → H y → H (x * y)) →
      (∀ x : G, H x → H (x⁻¹)) ∧
      ∃ r : G → G,
        (∀ x : G, L (r x) ∧ H (x⁻¹ * r x) ∧
          ∀ z : G, L z → H (x⁻¹ * z) → z = r x) ∧
        (∀ x y : G, (r x = r y ↔ H (x⁻¹ * y))) ∧
        (∀ i : Fin n, (∀ x y : G, c (x * y) i = c x i + c y i) →
          ∀ (x : G) (k : ℤ), k < b i → (c (r x) i).coeff k = (c x i).coeff k)
) := by
  classical
  intro R G _ _ n c b h1 htri H L hm
  have hunit : H 1 := by intro i k _; simp [h1]
  have ex (x : G) (l : ℕ) (hl : l ≤ n) : ∃ y, H y ∧
      ∀ i : Fin n, i.val < l → ∀ k, b i ≤ k → (c (x*y) i).coeff k = 0 := by
    induction l with
    | zero => exact ⟨1,hunit,by simp⟩
    | succ l ih =>
      obtain ⟨y,hy,ht⟩ := ih (by omega)
      let i : Fin n := ⟨l,hl⟩
      let u := c (x*y) i
      let w := c y i + HahnSeries.truncLT (b i) u - u
      let z := c.symm (Function.update (c y) i w)
      have hz : c z = Function.update (c y) i w := c.apply_symm_apply _
      have low (j) (hj : j < i) : c z j = c y j := by rw [hz,Function.update_of_ne hj.ne]
      refine ⟨z,?_,?_⟩
      · intro j k hk
        by_cases h : j = i
        · subst j
          rw [hz,Function.update_self]
          simp [w,HahnSeries.coeff_truncLT_of_lt hk,hy i k hk]
        · rw [hz,Function.update_of_ne h,hy j k hk]
      · intro j hj k hk
        have hji : j ≤ i := by change j.val ≤ l; omega
        have he := htri j x z y (fun t h => low t (lt_of_lt_of_le h hji))
        rcases hji.eq_or_lt with rfl|hlt
        · have heq : c (x*z) i = HahnSeries.truncLT (b i) (c (x*y) i) := by
            rw [hz,Function.update_self] at he
            unfold w u at he
            rw [sub_eq_iff_eq_add.mp he]
            abel
          rw [heq,HahnSeries.coeff_truncLT_of_le hk]
        · rw [low j hlt] at he
          rw [sub_left_inj.mp he]
          exact ht j hlt k hk
  have inv (x : G) (hx : H x) : H x⁻¹ := by
    obtain ⟨y,hy,h⟩ := ex x n le_rfl
    have he : x*y = 1 := by
      apply c.injective
      funext i
      apply HahnSeries.ext
      funext k
      rw [h1]
      rcases lt_or_ge k (b i) with hk|hk
      · exact hm _ _ hx hy i k hk
      · exact h i i.isLt k hk
    rwa [eq_inv_of_mul_eq_one_right he] at hy
  have unique (x a d : G) (ha : L a) (hd : L d)
      (hxa : H (x⁻¹*a)) (hxd : H (x⁻¹*d)) : a = d := by
    apply c.injective
    funext i
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin n → _ → _)).induction with
    | h i ih =>
      apply HahnSeries.ext
      funext k
      rcases lt_or_ge k (b i) with hk|hk
      · have hi := htri i x⁻¹ a d ih
        have he := congrArg (fun u : LaurentSeries R => u.coeff k) hi
        simpa [hxa i k hk,hxd i k hk] using he
      · rw [ha i k hk,hd i k hk]
  have all (x : G) : ∃ z, L z ∧ H (x⁻¹*z) := by
    obtain ⟨y,hy,he⟩ := ex x n le_rfl
    exact ⟨x*y,fun i => he i i.isLt,by simpa using (show H y from hy)⟩
  choose r hr hr' using all
  refine ⟨inv,r,fun x => ⟨hr _,hr' _,fun z l h => unique x z _ l (hr _) h (hr' _)⟩,?_,?_⟩
  · intro x y
    constructor
    · intro e
      have h := hm _ _ (hr' x) (inv _ (hr' y))
      simpa [e,mul_assoc] using h
    · intro h
      refine unique x _ _ (hr _) (hr _) (hr' x) ?_
      simpa [mul_assoc] using hm _ _ h (hr' y)
  · intro i hi x k hk
    have he : c x i + c (x⁻¹ * r x) i = c (r x) i := by rw [← hi]; simp
    rw [← he]
    simp [hr' x i k hk]

