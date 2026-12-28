import Mathlib

open Polynomial

set_option maxHeartbeats 400000 in
private theorem invSqPoly {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (s : Multiset K) (h : 0 ∉ s) :
    ∃ q : K[X], (s.map (X - C ·)).prod ∣ X * q ^ 2 - 1 := by
  classical
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons a s ih =>
    simp only [Multiset.mem_cons, not_or] at h
    have ha : a ≠ 0 := Ne.symm h.1
    obtain ⟨q,u,hu⟩ := ih h.2
    let P := (s.map (X - C ·)).prod
    change X * q ^ 2 - 1 = P * u at hu
    have hv := congrArg (eval a) hu
    simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_one] at hv
    have hz : ∃ z : K, u.eval a + 2*a*q.eval a*z + a*P.eval a*z^2 = 0 := by
      by_cases hp : P.eval a = 0
      · have hq : q.eval a ≠ 0 := by
          intro he
          simp [hp,he] at hv
        use -(u.eval a)/(2*a*q.eval a)
        rw [hp]
        field_simp
        <;> ring
      · obtain ⟨d,hd⟩ := IsAlgClosed.isSquare a⁻¹
        have hd' : a*d^2 = 1 := by rw [pow_two, ← hd, mul_inv_cancel₀ ha]
        let z := (d - q.eval a)/P.eval a
        have he : q.eval a + P.eval a*z = d := by
          unfold z
          rw [mul_div_cancel₀ _ hp]
          ring
        rw [← he] at hd'
        refine ⟨z, ?_⟩
        apply mul_left_cancel₀ hp
        rw [mul_zero]
        linear_combination hd' - hv
    obtain ⟨z,hz⟩ := hz
    have hdiv : X - C a ∣ u + 2*X*q*C z + X*P*(C z)^2 := by
      rw [dvd_iff_isRoot, IsRoot]
      simpa using hz
    obtain ⟨w,hw⟩ := hdiv
    refine ⟨q + P*C z, w, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons]
    change X * (q + P * C z) ^ 2 - 1 = (X - C a)*P*w
    rw [show (X - C a)*P*w = P*((X - C a)*w) by ring, ← hw]
    linear_combination hu

private theorem polyForEnd {K V : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K V) (hi : Function.Injective A) :
    ∃ q : K[X], A * (aeval A q)^2 = 1 := by
  classical
  let e := LinearEquiv.ofBijective A ⟨hi, (LinearMap.injective_iff_surjective.mp hi)⟩
  have hd : LinearMap.det A ≠ 0 := e.isUnit_det'.ne_zero
  have hn : 0 ∉ A.charpoly.roots := by
    intro h
    have he := (mem_roots A.charpoly_monic.ne_zero).mp h
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at he
    rw [LinearMap.det_eq_sign_charpoly_coeff, he, mul_zero] at hd
    exact hd rfl
  obtain ⟨q,hq⟩ := invSqPoly A.charpoly.roots hn
  rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic] at hq
  refine ⟨q, sub_eq_zero.mp ?_⟩
  simpa only [map_sub,map_mul,map_pow,aeval_X,map_one] using
    aeval_eq_zero_of_dvd_aeval_eq_zero hq A.aeval_self_charpoly

set_option maxHeartbeats 400000 in

theorem Conjectures.Liuxiv.Hu120IsometricConjugacy : (∀ (K G V : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (B : LinearMap.BilinForm K V) (χ : G →* Kˣ) (ρ σ : G →* (V ≃ₗ[K] V)),
  B.Nondegenerate → (B.IsSymm ∨ B.IsAlt) →
  (∀ g x y, B (ρ g x) (ρ g y) = (χ g : K) * B x y) →
  (∀ g x y, B (σ g x) (σ g y) = (χ g : K) * B x y) →
  (∃ a : V ≃ₗ[K] V, ∀ g x, a (ρ g x) = σ g (a x)) →
  ∃ u : V ≃ₗ[K] V, (∀ g x, u (ρ g x) = σ g (u x)) ∧
    (∀ x y, B (u x) (u y) = B x y) ∧
    (Odd (Module.finrank K V) → LinearMap.det u.toLinearMap = 1)) := by
  classical
  intro K G V _ _ _ _ _ _ _ B χ ρ σ hB hs hr ht ha
  obtain ⟨a,ha⟩ := ha
  let A : Module.End K V := (B.comp a.toLinearMap a.toLinearMap).symmCompOfNondegenerate B hB
  have hA (x y : V) : B (A x) y = B (a x) (a y) :=
    (B.comp a.toLinearMap a.toLinearMap).symmCompOfNondegenerate_left_apply hB y x
  have hsym (x y : V) : B (A x) y = B x (A y) := by
    rcases hs with h | h
    · rw [hA, h.eq x, hA, h.eq]
    · rw [hA, ← h.neg_eq (A y), hA, h.neg_eq]
  have extB {x y : V} (h : ∀ z, B x z = B y z) : x = y := by
    apply (B.toDual hB).injective
    exact LinearMap.ext h
  have hi : Function.Injective A := by
    intro x y h
    apply a.injective
    apply extB
    intro z
    obtain ⟨w,rfl⟩ := a.surjective z
    rw [← hA, ← hA, h]
  have hc (g : G) (x : V) : A (ρ g x) = ρ g (A x) := by
    apply extB
    intro z
    obtain ⟨y,rfl⟩ := (ρ g).surjective z
    rw [hA,ha,ha,ht,hr,hA]
  obtain ⟨q,hq⟩ := polyForEnd A hi
  have hcomm (p : K[X]) : aeval A p * A = A * aeval A p := by
    simpa only [map_mul,aeval_X] using congrArg (aeval A) (mul_comm p X)
  have hpoly (p : K[X]) :
      (∀ x y, B (aeval A p x) y = B x (aeval A p y)) ∧
      (∀ g x, aeval A p (ρ g x) = ρ g (aeval A p x)) := by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [aeval_C]
      constructor
      · intro x y
        change B (c • x) y = B x (c • y)
        rw [map_smul, LinearMap.smul_apply, map_smul]
      · intro g x
        change c • ρ g x = ρ g (c • x)
        rw [map_smul]
    | add p r hp hq' =>
      rw [map_add]
      constructor
      · intro x y
        simp only [LinearMap.add_apply,map_add,hp.1,hq'.1]
      · intro g x
        simp only [LinearMap.add_apply,map_add,hp.2,hq'.2]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc]
      let p := C c * X^n
      rw [map_mul (aeval A) (C c * X ^ n) X, aeval_X]
      constructor
      · intro x y
        change B (aeval A p (A x)) y = B x ((aeval A p * A) y)
        rw [hcomm]
        exact (ih.1 (A x) y).trans (hsym x (aeval A p y))
      · intro g x
        change aeval A p (A (ρ g x)) = ρ g (aeval A p (A x))
        rw [hc]
        exact ih.2 g (A x)
  let Q := aeval A q
  have hsq (x : V) : A (Q (Q x)) = x := by
    rw [pow_two] at hq
    exact DFunLike.congr_fun hq x
  have hqi : Function.Injective Q := by
    intro x y h
    exact (hsq x).symm.trans ((congrArg (fun z => A (Q z)) h).trans (hsq y))
  let u := (LinearEquiv.ofBijective Q ⟨hqi,LinearMap.injective_iff_surjective.mp hqi⟩).trans a
  have hu : ∀ g x, u (ρ g x) = σ g (u x) := by
    intro g x
    change a (aeval A q (ρ g x)) = σ g (a (aeval A q x))
    rw [(hpoly q).2, ha]
  have he : ∀ x y, B (u x) (u y) = B x y := by
    intro x y
    change B (a (Q x)) (a (Q y)) = B x y
    rw [← hA, hsym]
    calc
      _ = B x (Q (A (Q y))) := (hpoly q).1 x _
      _ = B x y := by
        change B x ((aeval A q * A) (Q y)) = B x y
        rw [hcomm]
        exact congrArg (B x) (hsq y)
  let b := Module.finBasis K V
  have hc : B.comp u.toLinearMap u.toLinearMap = B := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    exact he x
  have hh := LinearMap.BilinForm.toMatrix_comp b b B u.toLinearMap u.toLinearMap
  rw [hc] at hh
  have hd := congrArg Matrix.det hh
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hd
  have hne := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
  have hsq : LinearMap.det u.toLinearMap ^ 2 = 1 := by
    apply mul_right_cancel₀ hne
    rw [one_mul]
    exact (show _ = _ from (by ring : LinearMap.det u.toLinearMap ^ 2 * (B.toMatrix b).det =
      LinearMap.det u.toLinearMap * (B.toMatrix b).det * LinearMap.det u.toLinearMap)).trans hd.symm
  rcases sq_eq_one_iff.mp hsq with hp | hn
  · exact ⟨u, hu, he, fun _ => hp⟩
  refine ⟨u.trans (LinearEquiv.neg K), ?_, ?_, ?_⟩
  · intro g x
    change -u (ρ g x) = σ g (-u x)
    rw [map_neg, hu]
  · intro x y
    change B (-u x) (-u y) = B x y
    simp [he]
  · intro ho
    have eq : (u.trans (LinearEquiv.neg K)).toLinearMap = (-1 : K) • u.toLinearMap := by
      apply LinearMap.ext
      intro x
      change -u x = (-1 : K) • u x
      rw [neg_one_smul]
    rw [eq, LinearMap.det_smul, ho.neg_one_pow, hn, neg_mul_neg, one_mul]
