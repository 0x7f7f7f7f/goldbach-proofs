import Mathlib

theorem Conjectures.LanglandsBridges.TorusVacuumCoefficientAndTwoReturns : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (C Y D : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} Y] [CategoryTheory.Category.{0} D]
      [CategoryTheory.Preadditive Y] [CategoryTheory.Preadditive D]
      [∀ X Z : Y, Module k (Quiver.Hom X Z)]
      [∀ X Z : D, Module k (Quiver.Hom X Z)]
      (L : CategoryTheory.Functor Y C) (R : CategoryTheory.Functor C Y)
      (J : CategoryTheory.Functor D Y) (o : Y) (O : D),
      let U := fun P : Y => Quiver.Hom o P
      let V := fun P : D => Quiver.Hom O P
      let c : {X Z : Y} → U X → Quiver.Hom X Z → U Z :=
        fun {X Z} f g => CategoryTheory.CategoryStruct.comp f g
      let d : {X Z : D} → V X → Quiver.Hom X Z → V Z :=
        fun {X Z} f g => CategoryTheory.CategoryStruct.comp f g
      ∀ (ι : ∀ P : Y, U P →ₗ[k] U (R.obj (L.obj P)))
        (adj : ∀ P : D, U (J.obj P) ≃ₗ[k] V P),
        (∀ P, Function.Bijective (ι P)) →
        (∀ P Q (a : Quiver.Hom P Q) (x : U P),
          ι Q (c x a) = c (ι P x) (R.map (L.map a))) →
        (∀ P Q (a : Quiver.Hom P Q) (x : U (J.obj P)),
          adj Q (c x (J.map a)) = d (adj P x) a) →
        (∃! W : ∀ P : D, U (R.obj (L.obj (J.obj P))) ≃ₗ[k] V P,
          (∀ P x, W P (ι (J.obj P) x) = adj P x) ∧
          ∀ P Q (a : Quiver.Hom P Q) x,
            W Q (c x (R.map (L.map (J.map a)))) = d (W P x) a) ∧
        ∀ (q n : ℕ) (A B : Matrix (Fin n) (Fin n) k),
          (1 < q → A * B = 1 → B * A = 1 →
            (∃ h : ℕ, 0 < h ∧ A ^ h = ((q : k) ^ h) • (1 : Matrix (Fin n) (Fin n) k)) →
            let I := Finset (Fin n)
            let degreeZero := {u : I → k | ∀ s : I, (s.card ≠ 0 → u s = 0)}
            let str := fun M : Matrix (Fin n) (Fin n) k =>
              ∑ s : I, (-1 : k) ^ s.card *
                (M.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det
            (∀ x ∈ degreeZero, ∃! a : k,
              x = fun s : I => if s = ∅ then a else 0) ∧
            str A = (1 - A).det ∧ str B = (1 - B).det ∧
            str A ≠ 0 ∧ str B ≠ 0)) := by
  classical
  intro k _ _ C Y D _ _ _ _ _ _ _ L R J o O U V c d ι adj hi hn hAdj
  constructor
  · let W := fun P => (LinearEquiv.ofBijective (ι (J.obj P)) (hi _)).symm.trans (adj P)
    have hw (P) (x) : W P (ι (J.obj P) x) = adj P x := by
      exact congrArg (adj P) ((LinearEquiv.ofBijective (ι (J.obj P)) (hi _)).symm_apply_apply x)
    refine ⟨W,⟨hw,?_⟩,?_⟩
    · intro P Q a x
      obtain ⟨y,rfl⟩ := (hi (J.obj P)).2 x
      rw [← hn,hw,hw,hAdj]
    · rintro Z ⟨hz,_⟩
      funext P
      apply LinearEquiv.ext
      intro x
      obtain ⟨y,rfl⟩ := (hi (J.obj P)).2 x
      rw [hz,hw]
  intro q n A B hq hab hba hpow I degreeZero str
  have expansion (M : Matrix (Fin n) (Fin n) k) : str M = (1 - M).det := by
    let N : Matrix (Fin n) (Fin n) k := 1
    let f := (@Matrix.detRowAlternating (Fin n) _ _ k _).toMultilinearMap
    rw [sub_eq_neg_add]
    change str M = f ((fun j => (-M) j) + fun j => N j)
    rw [MultilinearMap.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    let e := Equiv.sumCompl (fun j : Fin n => j ∈ s)
    let X : Matrix (Fin n) (Fin n) k :=
      Matrix.of (s.piecewise (fun j => (-M) j) (fun j => N j))
    let V := {j : Fin n // j ∉ s}
    let a : Matrix (↥s) (↥s) k := M.submatrix Subtype.val Subtype.val
    let b : Matrix (↥s) V k := (-M).submatrix Subtype.val Subtype.val
    have key : X.submatrix e e = Matrix.fromBlocks (-a) b 0 1 := by
      ext u v
      rcases u with x|x <;> rcases v with y|y
      · simp [X,e,a,Finset.piecewise,x.property]
      · simp [X,e,b,Finset.piecewise,x.property]
      · have hne : x.val ≠ y.val := by
          intro h
          exact x.property (h.symm ▸ y.property)
        simp [X,e,N,Finset.piecewise,x.property,Matrix.one_apply,hne]
      · simp [X,e,N,Finset.piecewise,x.property,Matrix.one_apply,Subtype.val_inj]
    change (-1 : k)^s.card * a.det = X.det
    rw [← Matrix.det_submatrix_equiv_self e X,key,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, Matrix.det_neg,Fintype.card_coe]
  refine ⟨?_,expansion A,expansion B,?_⟩
  · intro x hx
    refine ⟨x ∅,?_,?_⟩
    · funext s
      by_cases hs : s = ∅
      · simp [hs]
      · rw [if_neg hs]
        exact hx s (mt Finset.card_eq_zero.mp hs)
    · intro b hb
      simpa using (congrFun hb ∅).symm
  obtain ⟨h,hh,he⟩ := hpow
  have hq1 : (q : k)^h - 1 ≠ 0 := sub_ne_zero.mpr (by
    have hne : q^h ≠ 1 := ne_of_gt (one_lt_pow₀ hq hh.ne')
    exact_mod_cast hne)
  have hd : (A ^ h - 1).det ≠ 0 := by
    rw [he,← show ((q:k)^h - 1) • (1 : Matrix (Fin n) (Fin n) k) =
      ((q:k)^h) • 1 - 1 by rw [sub_smul,one_smul],Matrix.det_smul, Matrix.det_one,mul_one]
    exact pow_ne_zero _ hq1
  have ha : (1 - A).det ≠ 0 := by
    intro hz
    apply hd
    rw [← geom_sum_mul, Matrix.det_mul,← neg_sub 1 A,Matrix.det_neg,hz,mul_zero,mul_zero]
  have hb : B.det ≠ 0 := by
    have he' := congrArg Matrix.det hba
    rw [Matrix.det_mul,Matrix.det_one] at he'
    exact left_ne_zero_of_mul_eq_one he'
  rw [expansion A,expansion B]
  refine ⟨ha,?_⟩
  rw [show 1 - B = -B * (1 - A) by rw [neg_mul,mul_sub,mul_one,hba,neg_sub],
    Matrix.det_mul,Matrix.det_neg]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hb) ha
