import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.AdjointSatakeUnitBracketRetract : (by
  classical
  exact
    ∀ (E G C : Type) [Field E] [CharZero E] [Group G] [CategoryTheory.Category.{0} C],
      let I := Fin 133
      let V := I → E
      let A := E × V
      let B := Matrix I I E
      let basis := fun i : I => (Pi.single i (1 : E) : V)
      ∀ (rho : G →* B) (ad : V →ₗ[E] B),
        let R := fun g (x : A) => (x.1, (rho g).mulVec x.2)
        let S := fun g (M : B) => rho g * M * rho (g⁻¹)
        let ab := fun f : A →ₗ[E] B => ∀ g x, f (R g x) = S g (f x)
        let ba := fun f : B →ₗ[E] A => ∀ g M, f (S g M) = R g (f M)
        (∀ x y, Matrix.trace (ad x * ad y) = ∑ i, x i * y i) →
        (∀ x, Matrix.transpose (ad x) = -ad x) →
        (∀ g x, ad ((rho g).mulVec x) = S g (ad x)) →
        ∃ (f : A →ₗ[E] B) (r : B →ₗ[E] A),
          ab f ∧ ba r ∧
          (∀ t x, f (t,x) = t • (1 : B) + ad x) ∧
          (∀ M, r M = (Matrix.trace M / 133,
            fun i => Matrix.trace (ad (basis i) * M))) ∧
          r.comp f = LinearMap.id ∧
          (∀ t x, Matrix.transpose (f (t,x)) = f (t,-x)) ∧
          ∀ (T H : C)
            (unit : Module.End E A → Quiver.Hom T T)
            (inH : (A →ₗ[E] B) → Quiver.Hom T H)
            (outH : (B →ₗ[E] A) → Quiver.Hom H T),
            (unit LinearMap.id = CategoryTheory.CategoryStruct.id T →
             (∀ u v, (ab u → ba v →
               CategoryTheory.CategoryStruct.comp (inH u) (outH v) = unit (v.comp u))) →
             CategoryTheory.CategoryStruct.comp (inH f) (outH r) =
               CategoryTheory.CategoryStruct.id T)) := by
  classical
  intro E G C _ _ _ _ I V A B basis ρ ad R S ab ba pair skew act
  have t0 (x : V) : Matrix.trace (ad x) = 0 := by
    have h := Matrix.trace_transpose (ad x)
    rw [skew,Matrix.trace_neg] at h
    exact (mul_eq_zero.mp (show (2:E) * Matrix.trace (ad x) = 0 by
      rw [two_mul,← neg_eq_iff_add_eq_zero]; exact h)).resolve_left (by norm_num)
  let pr : B →ₗ[E] V :=
    { toFun := fun M i => Matrix.trace (ad (basis i) * M)
      map_add' := by intro M N; funext i; rw [mul_add, Matrix.trace_add]; rfl
      map_smul' := by intro t M; funext i; rw [mul_smul_comm, Matrix.trace_smul]; rfl }
  have pe (x : V) (M : B) :
      Matrix.trace (ad x * M) = Matrix.trace (ad x * ad (pr M)) := by
    rw [pair]
    have h : x = ∑ i : I, x i • basis i := by
      funext j
      simp [Finset.sum_apply,basis,Pi.single_apply]
    conv_lhs => rw [h]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    rw [Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.trace_smul]; rfl
  have one (g : G) : ρ g * ρ (g⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have ts (g : G) (M : B) : Matrix.trace (S g M) = Matrix.trace M := by
    unfold S
    rw [Matrix.trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,one_mul]
  have eqv (g : G) (M : B) : pr (S g M) = (ρ g).mulVec (pr M) := by
    have hh (x : V) (P : B) : Matrix.trace (ad x * S g P) =
        Matrix.trace (ad ((ρ g⁻¹).mulVec x) * P) := by
      rw [act]
      unfold S
      rw [inv_inv,← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle]
      simp only [mul_assoc]
    funext i
    change Matrix.trace (ad (basis i) * S g M) = _
    rw [hh,pe,← hh,← act,pair]
    simp [basis,Pi.single_apply]
  let f : A →ₗ[E] B :=
    { toFun := fun x => x.1 • (1 : B) + ad x.2
      map_add' := by intro x y; simp [A,V,B,add_smul,add_add_add_comm]
      map_smul' := by intro t x; simp [A,V,B,smul_add,smul_smul] }
  let r : B →ₗ[E] A :=
    { toFun := fun M => (Matrix.trace M / 133,pr M)
      map_add' := by intro x y; rw [Matrix.trace_add,add_div,map_add]; rfl
      map_smul' := by intro t x; rw [Matrix.trace_smul,smul_eq_mul,mul_div_assoc,map_smul]; rfl }
  have hf : ab f := by
    intro g x
    change x.1 • (1:B) + ad ((ρ g).mulVec x.2) = S g (x.1 • 1 + ad x.2)
    rw [act]
    unfold S
    rw [mul_add, add_mul,mul_smul_comm,mul_one,smul_mul_assoc,one]
  have hr : ba r := by
    intro g M
    exact Prod.ext (congrArg (· / 133) (ts g M)) (eqv g M)
  have re : r.comp f = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨t,x⟩
    apply Prod.ext
    · change Matrix.trace (t • (1:B) + ad x) / 133 = t
      rw [Matrix.trace_add, t0, add_zero, Matrix.trace_smul,Matrix.trace_one]
      simp only [I,Fintype.card_fin,smul_eq_mul]
      norm_num
    · funext i
      change Matrix.trace (ad (basis i) * (t • (1:B) + ad x)) = x i
      rw [mul_add,mul_smul_comm,mul_one,Matrix.trace_add,Matrix.trace_smul,t0,pair]
      simp [basis,Pi.single_apply]
  refine ⟨f,r,hf,hr,fun _ _ => rfl,fun _ => rfl,re,?_,?_⟩
  · intro t x
    change Matrix.transpose (t • (1:B) + ad x) = t • (1:B) + ad (-x)
    rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,skew,map_neg]
  · intro T H unit put out hu hc
    rw [hc f r hf hr,re,hu]
