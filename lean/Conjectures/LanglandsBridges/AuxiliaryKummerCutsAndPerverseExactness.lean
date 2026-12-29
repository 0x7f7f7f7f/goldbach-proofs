import Mathlib

private theorem kummer_part :
    (∀ (k : Type) [Field k] (f b t r s : k),
      let h := f + t*b
      let w := r+s
      (h + t*w = 0 →
        ((r ≠ 0 ∨ s ≠ 0) ∧ t = 0 ∧ b+w = 0 ∧ r*s ≠ 0 ↔
          t = 0 ∧ f = 0 ∧ w = -b ∧ r*s ≠ 0)) ∧
      (h + t*r + s = 0 →
        (s = 0 ∧ b+r = 0 ∧ (r = 0 ∨ t = 0) ↔
          h = 0 ∧ r = -b ∧ s = 0 ∧ t*b = 0)) ∧
      (∀ u : k, (u ≠ 0 →
        (t+h*u = 0 ↔ h+t*u⁻¹ = 0) ∧
        -h-t*u⁻¹ = -(t*(1+b*u)+f*u)*u⁻¹)) ∧
      (let U := {v : Option k | v ≠ some 0 ∧ v ≠ some w}
       let z : Option k → k := fun v => v.elim (-1) (fun x => x/(w-x))
       let y : Option k → k := fun v => v.elim 0 (fun x => x⁻¹)
       (w ≠ 0 → Set.BijOn z U {x | x ≠ 0}) ∧
       (w = 0 → Set.BijOn y U Set.univ ∧ ∀ v ∈ U, z v = -1))) := by
  intro k _ f b t r s h w
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    constructor
    · rintro ⟨_,ht,hw,hrs⟩
      refine ⟨ht, ?_, ?_, hrs⟩
      · simpa [h,ht] using he
      · linear_combination hw
    · rintro ⟨ht,_,hw,hrs⟩
      exact ⟨Or.inl (left_ne_zero_of_mul hrs), ht, by rw [hw,add_neg_cancel], hrs⟩
  · intro he
    constructor
    · rintro ⟨hs,hb,hz⟩
      have hr : r = -b := by linear_combination hb
      have htr : t*r = 0 := by rcases hz with e|e <;> simp [e]
      refine ⟨by simpa [hs,htr] using he, hr, hs, ?_⟩
      simpa [hr] using htr
    · rintro ⟨_,hr,hs,htb⟩
      refine ⟨hs, by rw [hr,add_neg_cancel], ?_⟩
      rcases mul_eq_zero.mp htb with h₁|h₂
      · exact Or.inr h₁
      · exact Or.inl (by rw [hr,h₂,neg_zero])
  · intro u hu
    constructor
    · have he : t + h*u = (h+t*u⁻¹)*u := by field_simp; ring
      rw [he,mul_eq_zero,or_iff_left hu]
    · unfold h
      field_simp
      ring
  · intro U z y
    have mem (x : k) : some x ∈ U ↔ x ≠ 0 ∧ x ≠ w := by simp [U]
    have mem0 : none ∈ U := by simp [U]
    have formula {x : k} (hx : some x ∈ U) (t : k) :
        z (some x) = t ↔ x*(1+t) = t*w := by
      change x/(w-x) = t ↔ _
      rw [div_eq_iff (sub_ne_zero.mpr ((mem _).mp hx).2.symm)]
      constructor <;> intro h₁ <;> linear_combination h₁
    constructor
    · intro hw
      have hn {x : k} (hx : some x ∈ U) : z (some x) ≠ -1 := by
        intro hz
        have he := (formula hx (-1)).mp hz
        exact hw (by simpa using he)
      refine ⟨?_,?_,?_⟩
      · rintro (_|x) hx
        · exact neg_ne_zero.mpr one_ne_zero
        · change z (some x) ≠ 0
          rw [Ne,formula hx]
          simpa using ((mem _).mp hx).1
      · rintro (_|x) hx (_|x') hx' he
        · rfl
        · exact False.elim (hn hx' he.symm)
        · exact False.elim (hn hx he)
        · apply congrArg some
          have ht : 1 + z (some x') ≠ 0 := by
            intro h₁
            exact hn hx' (by linear_combination h₁)
          exact mul_right_cancel₀ ht (((formula hx _).mp he).trans
            ((formula hx' _).mp rfl).symm)
      · intro u hu
        change u ≠ 0 at hu
        by_cases h₁ : u = -1
        · exact ⟨none, mem0, h₁.symm⟩
        have hd : 1+u ≠ 0 := fun h₂ => h₁ (by linear_combination h₂)
        let x := u*w/(1+u)
        have hx : x ∈ ({v : k | v ≠ 0 ∧ v ≠ w}) := by
          refine ⟨div_ne_zero (mul_ne_zero hu hw) hd, ?_⟩
          intro he
          have hh := (div_eq_iff hd).mp he
          exact hw (by linear_combination -hh)
        have hx' := (mem x).mpr hx
        exact ⟨some x,hx',(formula hx' _).mpr (div_mul_cancel₀ _ hd)⟩
    · intro hw
      refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_⟩
      · rintro (_|x) hx (_|x') hx' he
        · rfl
        · exact False.elim (inv_ne_zero ((mem _).mp hx').1 he.symm)
        · exact False.elim (inv_ne_zero ((mem _).mp hx).1 he)
        · exact congrArg some (inv_injective he)
      · intro u _
        by_cases hu : u = 0
        · exact ⟨none,mem0,hu.symm⟩
        exact ⟨some u⁻¹,(mem _).mpr (by simp [hu,hw]), inv_inv _⟩
      · rintro (_|x) hx
        · rfl
        · change x / (w - x) = -1
          rw [hw,zero_sub,div_neg,div_self ((mem _).mp hx).1]

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated in
private theorem triangle_part : (∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Limits.HasZeroObject C]
      [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C]
      [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor C i)]
      [CategoryTheory.Pretriangulated C],
      let H : C → C → Type := fun X Y => Quiver.Hom X Y
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} a b => CategoryTheory.CategoryStruct.comp a b
      let idc := fun X : C => CategoryTheory.CategoryStruct.id X
      let S := CategoryTheory.shiftFunctor C (1 : ℤ)
      let dist := fun (X Y Z : C) (a : H X Y) (b : H Y Z) (d : H Z (S.obj X)) =>
        CategoryTheory.Pretriangulated.Triangle.mk a b d ∈
          CategoryTheory.Pretriangulated.distinguishedTriangles (C := C)
      ∀ (A B D F U P M N E : C)
        (a : H A B) (b : H B D) (q : H D (S.obj A))
        (i : H D F) (j : H F (S.obj B))
        (e : H A E) (f : H E P) (p : H P (S.obj A))
        (k : H N M) (l : H M (S.obj N))
        (u : H N F) (v : H F U) (w : H U (S.obj N)),
        dist A B D a b q → dist B D F b i j →
        dist A E P e f p → idc E = 0 →
        dist N M M k (idc M) l → dist N F U u v w →
        (∃ z : H F (S.obj A), c i z = q ∧ c z (S.map a) = -j) ∧
        CategoryTheory.IsIso p ∧ CategoryTheory.IsIso v ∧
        (∀ z : H F (S.obj A), (c i z = q → c z (S.map a) = -j →
          CategoryTheory.IsIso z ∧
          ∃! h : H U P, c (c v h) p = z)) ∧
        Nonempty (CategoryTheory.Iso U P) ∧
        (∀ (I J Z : C) (g : H I J) (r : H J Z) (d : H Z (S.obj I)),
          (dist I J Z g r d → idc Z = 0 → CategoryTheory.IsIso g)) ∧
        (∀ (I J Z : C) (g : H Z I) (r : H I J) (d : H J (S.obj Z)),
          (dist Z I J g r d → idc Z = 0 → CategoryTheory.IsIso r))) := by
  intro C _ _ _ _ _ _
  dsimp only
  intro A B D F U P M N E a b q i j e f p k l u v w
    hfirst hsecond hthird hE hfourth hfifth
  have hp : IsIso p := (Triangle.isZero₂_iff_isIso₃ _ hthird).mp ((IsZero.iff_id_eq_zero E).mpr hE)
  have hN : IsZero N := (Triangle.isZero₁_iff_isIso₂ _ hfourth).mpr (inferInstanceAs (IsIso (𝟙 M)))
  have hv : IsIso v := (Triangle.isZero₁_iff_isIso₂ _ hfifth).mp hN
  have hrot := rot_of_distTriang _ hfirst
  have unitSq : b ≫ 𝟙 D = 𝟙 B ≫ b := by simp
  have ex : ∃ z : F ⟶ (shiftFunctor C (1:ℤ)).obj A,
      i ≫ z = q ∧ z ≫ (shiftFunctor C (1:ℤ)).map a = -j := by
    obtain ⟨z, h₁, h₂⟩ := complete_distinguished_triangle_morphism _ _ hsecond hrot
      (𝟙 B) (𝟙 D) unitSq
    change F ⟶ (shiftFunctor C (1:ℤ)).obj A at z
    change i ≫ z = 𝟙 D ≫ q at h₁
    change j ≫ (shiftFunctor C (1:ℤ)).map (𝟙 B) = z ≫ (-(shiftFunctor C (1:ℤ)).map a) at h₂
    refine ⟨z, h₁.trans (Category.id_comp q), ?_⟩
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Preadditive.comp_neg] at h₂
    exact (neg_eq_iff_eq_neg.mp h₂.symm)
  have iso (z : F ⟶ (shiftFunctor C (1:ℤ)).obj A)
      (h₁ : i ≫ z = q) (h₂ : z ≫ (shiftFunctor C (1:ℤ)).map a = -j) : IsIso z := by
    let φ : Triangle.mk b i j ⟶ (Triangle.mk a b q).rotate :=
      ⟨𝟙 B, 𝟙 D, z, unitSq, h₁.trans (Category.id_comp q).symm, by
        change j ≫ (shiftFunctor C (1:ℤ)).map (𝟙 B) = z ≫ (-(shiftFunctor C (1:ℤ)).map a)
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Preadditive.comp_neg, h₂, neg_neg]⟩
    exact isIso₃_of_isIso₁₂ φ hsecond hrot (inferInstanceAs (IsIso (𝟙 B)))
      (inferInstanceAs (IsIso (𝟙 D)))
  refine ⟨ex, hp, hv, ?_, ?_, ?_, ?_⟩
  · intro z h₁ h₂
    refine ⟨iso z h₁ h₂, inv v ≫ z ≫ inv p, by simp, ?_⟩
    intro h he
    apply (cancel_epi v).mp
    apply (cancel_mono p).mp
    simpa using he
  · obtain ⟨z,h₁,h₂⟩ := ex
    have := iso z h₁ h₂
    exact ⟨(asIso v).symm ≪≫ asIso z ≪≫ (asIso p).symm⟩
  · intro I J Z g r d hd hz
    exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp ((IsZero.iff_id_eq_zero Z).mpr hz)
  · intro I J Z g r d hd hz
    exact (Triangle.isZero₁_iff_isIso₂ _ hd).mp ((IsZero.iff_id_eq_zero Z).mpr hz)

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.AuxiliaryKummerCutsAndPerverseExactness : (by
  classical
  exact
    (∀ (k : Type) [Field k] (f b t r s : k),
      let h := f + t*b
      let w := r+s
      (h + t*w = 0 →
        ((r ≠ 0 ∨ s ≠ 0) ∧ t = 0 ∧ b+w = 0 ∧ r*s ≠ 0 ↔
          t = 0 ∧ f = 0 ∧ w = -b ∧ r*s ≠ 0)) ∧
      (h + t*r + s = 0 →
        (s = 0 ∧ b+r = 0 ∧ (r = 0 ∨ t = 0) ↔
          h = 0 ∧ r = -b ∧ s = 0 ∧ t*b = 0)) ∧
      (∀ u : k, (u ≠ 0 →
        (t+h*u = 0 ↔ h+t*u⁻¹ = 0) ∧
        -h-t*u⁻¹ = -(t*(1+b*u)+f*u)*u⁻¹)) ∧
      (let U := {v : Option k | v ≠ some 0 ∧ v ≠ some w}
       let z : Option k → k := fun v => v.elim (-1) (fun x => x/(w-x))
       let y : Option k → k := fun v => v.elim 0 (fun x => x⁻¹)
       (w ≠ 0 → Set.BijOn z U {x | x ≠ 0}) ∧
       (w = 0 → Set.BijOn y U Set.univ ∧ ∀ v ∈ U, z v = -1))) ∧
    (∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Limits.HasZeroObject C]
      [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C]
      [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor C i)]
      [CategoryTheory.Pretriangulated C],
      let H : C → C → Type := fun X Y => Quiver.Hom X Y
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} a b => CategoryTheory.CategoryStruct.comp a b
      let idc := fun X : C => CategoryTheory.CategoryStruct.id X
      let S := CategoryTheory.shiftFunctor C (1 : ℤ)
      let dist := fun (X Y Z : C) (a : H X Y) (b : H Y Z) (d : H Z (S.obj X)) =>
        CategoryTheory.Pretriangulated.Triangle.mk a b d ∈
          CategoryTheory.Pretriangulated.distinguishedTriangles (C := C)
      ∀ (A B D F U P M N E : C)
        (a : H A B) (b : H B D) (q : H D (S.obj A))
        (i : H D F) (j : H F (S.obj B))
        (e : H A E) (f : H E P) (p : H P (S.obj A))
        (k : H N M) (l : H M (S.obj N))
        (u : H N F) (v : H F U) (w : H U (S.obj N)),
        dist A B D a b q → dist B D F b i j →
        dist A E P e f p → idc E = 0 →
        dist N M M k (idc M) l → dist N F U u v w →
        (∃ z : H F (S.obj A), c i z = q ∧ c z (S.map a) = -j) ∧
        CategoryTheory.IsIso p ∧ CategoryTheory.IsIso v ∧
        (∀ z : H F (S.obj A), (c i z = q → c z (S.map a) = -j →
          CategoryTheory.IsIso z ∧
          ∃! h : H U P, c (c v h) p = z)) ∧
        Nonempty (CategoryTheory.Iso U P) ∧
        (∀ (I J Z : C) (g : H I J) (r : H J Z) (d : H Z (S.obj I)),
          (dist I J Z g r d → idc Z = 0 → CategoryTheory.IsIso g)) ∧
        (∀ (I J Z : C) (g : H Z I) (r : H I J) (d : H J (S.obj Z)),
          (dist Z I J g r d → idc Z = 0 → CategoryTheory.IsIso r))) ∧
    ∀ (Y X Z L : Type) (dy : Y → ℤ) (dx : X → ℤ) (dz : Z → ℤ)
      (pr : X → Y) (zero : Set X)
      (input : Y → Bool → ℤ → ℕ)
      (ambient : L → X → Bool → ℤ → ℕ)
      (test : L → Z → Bool → ℤ → ℕ),
      let perv := fun {J : Type} (dim : J → ℤ) (a : J → Bool → ℤ → ℕ) =>
        ∀ j q, (0 < q + dim j → a j false q = 0) ∧
          (q + dim j < 0 → a j true q = 0)
      perv dy input →
      (∀ x, let d := dx x - dy (pr x)
        0 ≤ d ∧ d ≤ 1 ∧ (x ∈ zero → d = 0)) →
      (∀ l x q, let d := dx x - dy (pr x)
        ambient l x false q ≤ input (pr x) false (q+1) +
          (if x ∈ zero then input (pr x) false q else 0) ∧
        ambient l x true q ≤ input (pr x) true (q-1+2*d)) →
      (∀ l, (perv dx (ambient l) → perv dz (test l))) →
      ∀ l, perv dx (ambient l) ∧ perv dz (test l)) := by
  classical
  refine ⟨kummer_part,triangle_part,?_⟩
  intro Y X Z L dy dx dz pr zero input ambient test perv hi hd ha ht l
  suffices h : perv dx (ambient l) from ⟨h,ht l h⟩
  intro x q
  obtain ⟨h0,h1,hz⟩ := hd x
  obtain ⟨hf,hr⟩ := ha l x q
  constructor
  · intro h
    rw [(hi (pr x) (q+1)).1 (by omega)] at hf
    by_cases hmem : x ∈ zero
    · have := hz hmem
      rw [if_pos hmem,(hi (pr x) q).1 (by omega)] at hf
      omega
    · rw [if_neg hmem] at hf
      omega
  · intro h
    rw [(hi (pr x) _).2 (by omega)] at hr
    omega
