import Mathlib

namespace CompanionCube

abbrev U := Fin 27
abbrev Code (E : Type) := U → U → U → E
abbrev Vec (E : Type) := U → E

noncomputable def bil {E : Type} [CommRing E] (C : Code E) (x y : Vec E) : Vec E :=
  fun k => ∑ i : U, ∑ j : U, x i * y j * C i j k

noncomputable def grad {E : Type} [CommRing E] (C : Code E) (x : Vec E) : Vec E :=
  bil C x x

noncomputable def norm3 {E : Type} [CommRing E] (C : Code E) (x : Vec E) : E :=
  ∑ k : U, x k * grad C x k

abbrev Words {A : Type} (l : A → ℕ) := (a : A) → Fin (l a) → U

noncomputable def word {A E : Type} [CommRing E] [Fintype A] (l : A → ℕ)
    (x : A → Vec E) (y : Words l) : E := ∏ a : A, ∏ j : Fin (l a), x a (y a j)

end CompanionCube

namespace CompanionCube

open Polynomial

variable {E A : Type} [Field E]

private noncomputable def overPoly (B : Code E) : Code E[X] :=
  fun i j k => C (B i j k)

private theorem evalBil (a : E) (B : Code E) (x y : Vec E[X]) (k : U) :
    eval a (bil (overPoly B) x y k) = bil B (fun i => eval a (x i)) (fun j => eval a (y j)) k := by
  simp only [bil, overPoly, eval_finsetSum, eval_mul, eval_C]

private theorem evalGrad (a : E) (B : Code E) (x : Vec E[X]) (k : U) :
    eval a (grad (overPoly B) x k) = grad B (fun i => eval a (x i)) k :=
  evalBil a B x x k

private theorem evalNorm (a : E) (B : Code E) (x : Vec E[X]) :
    eval a (norm3 (overPoly B) x) = norm3 B (fun i => eval a (x i)) := by
  simp only [norm3, eval_finsetSum, eval_mul, evalGrad]

private theorem gradStep {R : Type} [CommRing R] (B : Code R) (x d : Vec R) (b : R) (k : U) :
    grad B (fun i => x i + b * d i) k =
    grad B x k + b * (bil B x d k + bil B d x k + b * grad B d k) := by
  simp only [grad, bil, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Successive corrections lift any tangent line to each prescribed order. -/
private theorem liftLine (B : Code E) (p w : Vec E)
    (hs : Function.Surjective (fun d : Vec E => bil B p d + bil B d p)) (n : ℕ) :
    ∃ u r : Vec E[X], (∀ i, eval 0 (u i) = p i) ∧
      ∀ k, grad (overPoly B) u k = C (grad B p k) + X * C (w k) + X^(n+1) * r k := by
  induction n with
  | zero =>
    refine ⟨fun i => C (p i), fun k => -C (w k), fun i => eval_C, ?_⟩
    intro k
    simp only [grad, bil, overPoly, map_sum, map_mul]
    ring
  | succ n ih =>
    obtain ⟨u,r,hu,hr⟩ := ih
    obtain ⟨d,hd⟩ := hs (fun k => -eval 0 (r k))
    let D : Vec E[X] := fun i => C (d i)
    let e := fun k => r k + (bil (overPoly B) u D k + bil (overPoly B) D u k +
      X^(n+1) * grad (overPoly B) D k)
    have h : ∀ k, ∃ q : E[X], e k = X * q := by
      intro k
      change X ∣ e k
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      have hl : bil B p d k + bil B d p k = -eval 0 (r k) := congrFun hd k
      simp only [e, eval_add, eval_mul, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero n),
        zero_mul, add_zero, evalBil, hu, D, eval_C, hl, add_neg_cancel]
    choose q hq using h
    refine ⟨fun i => u i + X^(n+1) * D i, q, ?_, ?_⟩
    · intro i
      simp [hu]
    intro k
    rw [gradStep, hr, pow_succ X (n+1), mul_assoc, ← hq]
    dsimp only [e]
    ring

end CompanionCube


namespace CompanionCube
open Polynomial
open scoped Classical
variable {E A : Type} [Field E] [CharZero E] [Fintype A]

/-- A polynomial test vanishing on admissible gradients also vanishes along
any polynomial path through an admissible point. -/
private theorem vanishPath (l : A → ℕ) (B : Code E) (p : Vec E)
    (hp : norm3 B p ≠ 0) (c : Words l → E)
    (h : ∀ x : A → Vec E, (∀ a, norm3 B (x a) ≠ 0) →
      (∑ y, c y * word l (fun a => grad B (x a)) y) = 0)
    (u : A → Vec E[X]) (hu : ∀ a i, eval 0 (u a i) = p i) :
    (∑ y, C (c y) * word l (fun a => grad (overPoly B) (u a)) y) = 0 := by
  let N : E[X] := ∏ a, norm3 (overPoly B) (u a)
  have hn : N ≠ 0 := by
    intro he
    have e := congrArg (eval 0) he
    simp only [N, eval_prod, evalNorm, hu, eval_zero] at e
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hp) e
  refine (mul_eq_zero.mp (show N * _ = 0 from ?_)).resolve_left hn
  apply Polynomial.funext
  intro t
  simp only [N, eval_mul, eval_prod, evalNorm, eval_finsetSum, eval_C, eval_zero,
    word, evalGrad]
  let x := fun a i => eval t (u a i)
  by_cases ht : ∀ a, norm3 B (x a) ≠ 0
  · exact mul_eq_zero_of_right _ (h x ht)
  push Not at ht
  obtain ⟨a,ha⟩ := ht
  exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a) ha) _

/-- Restrict a polynomial test to an arbitrary line and lift through the
gradient up to one more than its degree. -/
private theorem syDense (l : A → ℕ) (B : Code E) (p : Vec E) (hp : norm3 B p ≠ 0)
    (hs : Function.Surjective (fun d : Vec E => bil B p d + bil B d p))
    (c : Words l → E)
    (h : ∀ x : A → Vec E, (∀ a, norm3 B (x a) ≠ 0) →
      (∑ y, c y * word l (fun a => grad B (x a)) y) = 0)
    (z : A → Vec E) : (∑ y, c y * word l z y) = 0 := by
  let Y : A → Vec E[X] := fun a i => C (grad B p i) + X * C (z a i - grad B p i)
  let P : E[X] := ∑ y, C (c y) * word l Y y
  let m := P.natDegree + 1
  choose u r hu hr using fun a => liftLine B p (fun i => z a i - grad B p i) hs P.natDegree
  let I : Ideal E[X] := Ideal.span {X^m}
  let φ := Ideal.Quotient.mk I
  have hf : φ (X^m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have he : ∀ a k, φ (grad (overPoly B) (u a) k) = φ (Y a k) := by
    intro a k
    rw [hr]
    change φ (Y a k + X^m * r a k) = _
    rw [map_add, map_mul, hf, zero_mul, add_zero]
  have hzero : φ P = 0 := by
    have hh := congrArg φ (vanishPath l B p hp c h u hu)
    simp only [word, map_sum, map_prod, map_mul, he, map_zero] at hh
    simpa only [P, word, map_sum, map_prod, map_mul] using hh
  have hp0 : P = 0 := by
    by_contra ne
    have hd : X^m ∣ P := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    have ht := Polynomial.natDegree_le_of_dvd hd ne
    rw [natDegree_X_pow] at ht
    exact (Nat.not_succ_le_self _) ht
  have hv := congrArg (eval 1) hp0
  simpa only [P, word, Y, eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X,
    eval_C, one_mul, eval_zero, add_sub_cancel] using hv

end CompanionCube

namespace CompanionCube

private def syCode (i j k : U) : ℤ :=
  let u := min i (min j k)
  let v := max i (max j k)
  let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
  if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
    3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : ℤ)
  else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
    3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0

private def syRead : U → U :=
  ![0,10,9,7,6,21,4,3,18,2,1,14,13,12,11,15,25,24,8,23,22,5,20,19,17,16,26]

private def sySign (i : U) : ℤ :=
  if i ∈ [1,3,5,7,10,12,13,16,19,21,23,25] then -1 else 1

private def syEntry (i j : U) : ℤ :=
  if i = 0 then (if j = 15 then 1 else 0) + (if j = 26 then 1 else 0)
  else if i = 15 then (if j = 0 then 1 else 0) + (if j = 26 then 1 else 0)
  else if i = 26 then (if j = 0 then 1 else 0) + (if j = 15 then 1 else 0)
  else if j = i then sySign i else 0

private theorem syInvol : ∀ i : U, syRead (syRead i) = i := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem syTable : ∀ i j : U,
    syCode 0 j (syRead i) + syCode 15 j (syRead i) + syCode 26 j (syRead i) =
    syEntry i j := by
  decide +kernel

end CompanionCube

open CompanionCube in
private theorem syRegular : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E],
      let U := Fin 27
      let C := fun i j k : U =>
        let u := min i (min j k)
        let v := max i (max j k)
        let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
        if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
          3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : E)
        else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
          3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0
      ∃ x : Vec E, norm3 C x ≠ 0 ∧
        Function.Surjective (fun v : Vec E => bil C x v + bil C v x)) := by
  classical
  intro E _ _ U C
  let x : Vec E := fun i =>
    (if i = 0 then 1 else 0) + (if i = 15 then 1 else 0) + (if i = 26 then 1 else 0)
  have hx (f : U → E) : (∑ i : U, x i * f i) = f 0 + f 15 + f 26 := by
    simp [x, add_mul, ite_mul, Finset.sum_add_distrib]
  have hs (i j k : U) : C i j k = C j i k := by
    dsimp only [C]
    rw [min_left_comm i j k, max_left_comm i j k, add_comm i.val j.val]
  have hcast (i j k : U) : C i j k = (syCode i j k : E) := by
    simp only [C, syCode, apply_ite (fun z : ℤ => (z : E)), Int.cast_one,
      Int.cast_neg, Int.cast_zero]
  have ht (i j : U) :
      C 0 j (syRead i) + C 15 j (syRead i) + C 26 j (syRead i) = (syEntry i j : E) := by
    rw [hcast, hcast, hcast, ← Int.cast_add, ← Int.cast_add, syTable]
  have row (v : Vec E) (i : U) :
      bil C x v (syRead i) = ∑ j : U, v j * (syEntry i j : E) := by
    unfold bil
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc]
    rw [hx (fun a => v j * C a j (syRead i)), ← mul_add, ← mul_add, ht]
  have h0 (v : Vec E) : bil C x v 0 = v 15 + v 26 := by
    have h := row v 0
    rw [show syRead 0 = 0 from rfl] at h
    simpa [syEntry, apply_ite (fun z : ℤ => (z : E)), mul_add, mul_ite,
      Finset.sum_add_distrib] using h
  have h1 (v : Vec E) : bil C x v 15 = v 0 + v 26 := by
    have h := row v 15
    rw [show syRead 15 = 15 from rfl] at h
    simpa [syEntry, apply_ite (fun z : ℤ => (z : E)), mul_add, mul_ite,
      Finset.sum_add_distrib] using h
  have h2 (v : Vec E) : bil C x v 26 = v 0 + v 15 := by
    have h := row v 26
    rw [show syRead 26 = 26 from rfl] at h
    simpa [syEntry, apply_ite (fun z : ℤ => (z : E)), mul_add, mul_ite,
      Finset.sum_add_distrib] using h
  have hrest (v : Vec E) (i : U) (hi : i ≠ 0) (hj : i ≠ 15) (hk : i ≠ 26) :
      bil C x v (syRead i) = v i * (sySign i : E) := by
    rw [row]
    simp [syEntry, hi, hj, hk, apply_ite (fun z : ℤ => (z : E)), mul_ite]
  have hswap (v : Vec E) : bil C v x = bil C x v := by
    funext k
    unfold bil
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (v j), hs j i k]
  refine ⟨x, ?_, ?_⟩
  · unfold norm3 grad
    rw [hx, h0, h1, h2]
    norm_num [x]
  · intro y
    let a := (y 0 + y 15 + y 26) / 4
    let v : Vec E := fun i =>
      if i = 0 ∨ i = 15 ∨ i = 26 then a - y i / 2
      else y (syRead i) / (2 * (sySign i : E))
    refine ⟨v, ?_⟩
    change bil C x v + bil C v x = y
    rw [hswap]
    funext j
    suffices he : ∀ i : U, bil C x v (syRead i) + bil C x v (syRead i) = y (syRead i) by
      have hj := he (syRead j)
      rw [syInvol] at hj
      exact hj
    intro i
    by_cases hi : i = 0
    · subst i
      rw [show syRead 0 = 0 from rfl, h0]
      simp [v, a]
      ring
    by_cases hj : i = 15
    · subst i
      rw [show syRead 15 = 15 from rfl, h1]
      simp [v, a]
      ring
    by_cases hk : i = 26
    · subst i
      rw [show syRead 26 = 26 from rfl, h2]
      simp [v, a]
      ring
    have hn : (sySign i : E) ≠ 0 := by
      unfold sySign
      split <;> norm_num
    rw [hrest v i hi hj hk, ← two_mul, mul_left_comm]
    have hv : v i = y (syRead i) / (2 * (sySign i : E)) := by simp [v, hi, hj, hk]
    rw [hv, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)]

open CompanionCube in
private theorem sySpan {E A : Type} [Field E] [CharZero E] [Fintype A]
    (l : A → ℕ) (z : Words l → E)
    (hz : ∀ y : Words l, ∀ p : ∀ a, Equiv.Perm (Fin (l a)), z (fun a j => y a (p a j)) = z y) :
    z ∈ Submodule.span E (Set.range (word (E := E) l)) := by
  classical
  by_contra h
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem h
  let c : Words l → E := fun w => f (Pi.single w 1)
  have hfexp (u : Words l → E) : f u = ∑ w, c w * u w := by
    have he : u = ∑ w, u w • (Pi.single w 1 : Words l → E) := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      f u = f (∑ w, u w • (Pi.single w 1 : Words l → E)) := congrArg f he
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  let d : Words l → (A × U →₀ ℕ) := fun w =>
    ∑ a : A, ∑ j : Fin (l a), Finsupp.single (a, w a j) 1
  have heval (x : A × U → E) (y : Words l) :
      MvPolynomial.eval x (MvPolynomial.monomial (d y) (c y)) =
        c y * word l (fun a i => x (a, i)) y := by
    have hX (i : A × U) : MvPolynomial.monomial (Finsupp.single i 1) (1 : E) =
        MvPolynomial.X i := rfl
    dsimp only [d]
    rw [MvPolynomial.monomial_sum_index]
    simp only [MvPolynomial.monomial_sum_one, hX, map_mul, map_prod, MvPolynomial.eval_C,
      MvPolynomial.eval_X, word]
  have hp : (∑ y, MvPolynomial.monomial (d y) (c y)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, heval, map_zero]
    rw [← hfexp]
    exact LinearMap.mem_ker.mp (hf' (Submodule.subset_span (Set.mem_range_self _)))
  have hsum (m : A × U →₀ ℕ) : ∑ y with d y = m, c y = 0 := by
    have hc := congrArg (fun p : MvPolynomial (A × U) E => p.coeff m) hp
    simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Finset.sum_filter] using hc
  have hcount (y : Words l) (a : A) (i : U) :
      d y (a, i) = Fintype.card {j // y a j = i} := by
    dsimp only [d]
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single a]
    · simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]
    · intro b _ hb
      simp [Finsupp.finsetSum_apply, hb]
    · simp
  have heq (u v : Words l) (hd : d u = d v) : z u = z v := by
    let e (a : A) (i : U) : {j // u a j = i} ≃ {j // v a j = i} :=
      Fintype.equivOfCardEq (by rw [← hcount, ← hcount, hd])
    let p : ∀ a, Equiv.Perm (Fin (l a)) := fun a => Equiv.ofFiberEquiv (e a)
    have hv : (fun a j => v a (p a j)) = u := by
      funext a j
      exact Equiv.ofFiberEquiv_map (e a) j
    exact hv ▸ hz v p
  apply hf
  rw [hfexp, ← Finset.sum_fiberwise_of_maps_to (g := d)
    (t := Finset.univ.image d) (fun y hy => Finset.mem_image_of_mem d hy)]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hm
  calc
    _ = ∑ y with d y = d w, c y * z w := Finset.sum_congr rfl fun y hy =>
      congrArg (c y * ·) (heq y w (Finset.mem_filter.mp hy).2)
    _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

open CompanionCube in
private theorem syBlocks {E : Type} [Field E] (m n : ℕ) (C : Code E)
    (s : E) (w : Vec E) (y : Fin n → U) :
    (∑ x : (Fin m → Fin 3 → U) × (Fin n → Fin 2 → U),
      (∏ i : (Fin m × Fin 3) ⊕ (Fin n × Fin 2), w (Sum.elim
        (fun p => x.1 p.1 p.2) (fun p => x.2 p.1 p.2) i)) *
      ((∏ j : Fin m, s * C (x.1 j 0) (x.1 j 1) (x.1 j 2)) *
       (∏ j : Fin n, s * C (x.2 j 0) (x.2 j 1) (y j)))) =
      s^(m+n) * norm3 C w ^ m * ∏ j, grad C w (y j) := by
  classical
  let P (x : Fin 3 → U) := (∏ i, w (x i)) * (s * C (x 0) (x 1) (x 2))
  let Q (j : Fin n) (x : Fin 2 → U) := (∏ i, w (x i)) * (s * C (x 0) (x 1) (y j))
  let e₃ : (Fin 3 → U) ≃ U × U × U :=
    { toFun := fun x => (x 2, x 0, x 1)
      invFun := fun t => ![t.2.1, t.2.2, t.1]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := by intro t; rfl }
  have hP : (∑ x, P x) = s * norm3 C w := by
    calc
      _ = ∑ t : U × U × U, s * (w t.1 * (w t.2.1 * w t.2.2 * C t.2.1 t.2.2 t.1)) := by
        apply Fintype.sum_equiv e₃
        intro x
        change ((∏ i, w (x i)) * (s * C (x 0) (x 1) (x 2))) =
          s * (w (x 2) * (w (x 0) * w (x 1) * C (x 0) (x 1) (x 2)))
        rw [Fin.prod_univ_three]
        ring
      _ = _ := by
        simp only [Fintype.sum_prod_type, norm3, grad, bil, Finset.mul_sum]
  have hQ (j : Fin n) : (∑ x, Q j x) = s * grad C w (y j) := by
    calc
      _ = ∑ t : U × U, s * (w t.1 * w t.2 * C t.1 t.2 (y j)) := by
        apply Fintype.sum_equiv (finTwoArrowEquiv U)
        intro x
        change ((∏ i, w (x i)) * (s * C (x 0) (x 1) (y j))) =
          s * (w (x 0) * w (x 1) * C (x 0) (x 1) (y j))
        rw [Fin.prod_univ_two]
        ring
      _ = _ := by simp only [Fintype.sum_prod_type, grad, bil, Finset.mul_sum]
  calc
    _ = (∑ x : Fin m → Fin 3 → U, ∏ j, P (x j)) *
        (∑ x : Fin n → Fin 2 → U, ∏ j, Q j (x j)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
      dsimp only [P,Q,Sum.elim_inl,Sum.elim_inr]
      simp only [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [← Fintype.sum_pow P, ← Fintype.prod_sum Q, hP]
      simp_rw [hQ]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_pow, pow_add]
      ring

open CompanionCube in
private theorem syContract : (by
  classical
  exact
    ∀ (E A : Type) [Field E] [CharZero E] [Fintype A] (r l : A → ℕ)
      (C : Code E) (scale : A → E),
      let X := (a : A) → (Fin (r a - l a) → Fin 3 → U) × (Fin (l a) → Fin 2 → U)
      let Y := (a : A) → Fin (l a) → U
      let I := fun a : A => ((Fin (r a - l a) × Fin 3) ⊕ (Fin (l a) × Fin 2))
      let read := fun (x : X) (a : A) (i : I a) => Sum.elim
        (fun p => (x a).1 p.1 p.2) (fun p => (x a).2 p.1 p.2) i
      let perm := fun (x : X) (p : ∀ a, Equiv.Perm (I a)) =>
        (fun a => ((fun j i => read x a (p a (Sum.inl (j,i)))),
         (fun j i => read x a (p a (Sum.inr (j,i))))) : X)
      let f := fun (x : X) (y : Y) => ∏ a : A,
        (∏ j, scale a * C ((x a).1 j 0) ((x a).1 j 1) ((x a).1 j 2)) *
        (∏ j, scale a * C ((x a).2 j 0) ((x a).2 j 1) (y a j))
      let transform := fun (h : X → E) (y : Y) => ∑ x : X, h x * f x y
      let sym := fun h : X → E => ∀ x p, h (perm x p) = h x
      (∀ h, sym h → ∀ (y : Y) (p : ∀ a, Equiv.Perm (Fin (l a))),
        transform h (fun a j => y a (p a j)) = transform h y) ∧
      (∀ w : A → Vec E, ∃ h : X → E, sym h ∧
        ∀ y : Y, transform h y =
          (∏ a : A, scale a ^ (r a - l a + l a) * norm3 C (w a) ^ (r a - l a)) *
          word l (fun a => grad C (w a)) y)) := by
  classical
  intro E A _ _ _ r l C scale X Y I read perm f transform sym
  constructor
  · intro h hs y p
    let flip (q : ∀ a, Equiv.Perm (Fin (l a))) (x : X) : X :=
      fun a => ((x a).1, fun j => (x a).2 (q a j))
    let q := fun a => (p a).symm
    let e : X ≃ X :=
      { toFun := flip q
        invFun := flip p
        left_inv := by intro x; funext a; simp [flip,q]
        right_inv := by intro x; funext a; simp [flip,q] }
    let π (a : A) : Equiv.Perm (I a) :=
      Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (q a) (Equiv.refl _))
    unfold transform
    apply Fintype.sum_equiv e
    intro x
    have he : h (e x) = h x := hs x π
    rw [he]
    congr 1
    unfold f
    apply Finset.prod_congr rfl
    intro a _
    apply congrArg ((∏ j, scale a * C ((x a).1 j 0) ((x a).1 j 1) ((x a).1 j 2)) * ·)
    apply Fintype.prod_equiv (p a)
    intro j
    change scale a * C ((x a).2 j 0) ((x a).2 j 1) (y a (p a j)) =
      scale a * C ((x a).2 ((p a).symm (p a j)) 0) ((x a).2 ((p a).symm (p a j)) 1)
        (y a (p a j))
    rw [Equiv.symm_apply_apply]
  · intro w
    let h (x : X) := ∏ a : A, ∏ i : I a, w a (read x a i)
    refine ⟨h, ?_, ?_⟩
    · intro x p
      apply Finset.prod_congr rfl
      intro a _
      apply Fintype.prod_equiv (p a)
      intro i
      cases i <;> rfl
    intro y
    let U₁ (a : A) := (Fin (r a - l a) → Fin 3 → U) × (Fin (l a) → Fin 2 → U)
    let K (a : A) (z : U₁ a) : E :=
      (∏ i : I a, w a (Sum.elim (fun p => z.1 p.1 p.2) (fun p => z.2 p.1 p.2) i)) *
      ((∏ j, scale a * C (z.1 j 0) (z.1 j 1) (z.1 j 2)) *
       (∏ j, scale a * C (z.2 j 0) (z.2 j 1) (y a j)))
    calc
      _ = ∑ x : X, ∏ a : A, K a (x a) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold h f
        rw [← Finset.prod_mul_distrib]
      _ = ∏ a : A, ∑ z : U₁ a, K a z := (Fintype.prod_sum K).symm
      _ = _ := by
        unfold word
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro a _
        exact syBlocks _ _ C (scale a) (w a) (y a)

open CompanionCube in
open scoped Classical in
private theorem syReach {A E X P : Type} [Field E] [CharZero E] [Fintype A] [Fintype X]
    (l m : A → ℕ) (C : Code E) (scale : A → E) (hs : ∀ a, scale a ≠ 0)
    (perm : X → P → X) (f : X → Words l → E)
    (hspan : ∀ z : Words l → E, (∀ y : Words l, ∀ p : ∀ a, Equiv.Perm (Fin (l a)),
      z (fun a j => y a (p a j)) = z y) → z ∈ Submodule.span E (Set.range (word (E := E) l)))
    (hdense : ∀ c : Words l → E, (∀ x : A → Vec E, (∀ a, norm3 C (x a) ≠ 0) →
        (∑ y, c y * word l (fun a => grad C (x a)) y) = 0) →
        ∀ z : A → Vec E, (∑ y, c y * word l z y) = 0)
    (hpure : ∀ w : A → Vec E, ∃ h : X → E, (∀ x p, h (perm x p) = h x) ∧
      ∀ y : Words l, (∑ x : X, h x * f x y) =
        (∏ a : A, scale a ^ (m a + l a) * norm3 C (w a) ^ (m a)) *
        word l (fun a => grad C (w a)) y)
    (z : Words l → E) (hz : ∀ y : Words l, ∀ p : ∀ a, Equiv.Perm (Fin (l a)),
      z (fun a j => y a (p a j)) = z y) :
    ∃ h : X → E, (∀ x p, h (perm x p) = h x) ∧ ∀ y : Words l, (∑ x : X, h x * f x y) = z y := by
  classical
  let liftable (q : Words l → E) :=
    ∃ h : X → E, (∀ x p, h (perm x p) = h x) ∧ ∀ y, (∑ x, h x * f x y) = q y
  let S := Submodule.span E {q | liftable q}
  have hgrad (w : A → Vec E) (hw : ∀ a, norm3 C (w a) ≠ 0) :
      word l (fun a => grad C (w a)) ∈ S := by
    let d := ∏ a : A, scale a ^ (m a + l a) * norm3 C (w a) ^ m a
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ =>
      mul_ne_zero (pow_ne_zero _ (hs a)) (pow_ne_zero _ (hw a))
    apply (S.smul_mem_iff hd).mp
    obtain ⟨h,hi,hv⟩ := hpure w
    exact Submodule.subset_span (show liftable _ from ⟨h,hi,hv⟩)
  have hword (w : A → Vec E) : word l w ∈ S := by
    by_contra hw
    have hne : S.mkQ (word l w) ≠ 0 :=
      fun h => hw ((Submodule.Quotient.mk_eq_zero S).mp h)
    obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one E hne
    let φ := ψ.comp S.mkQ
    let c (y : Words l) := φ (Pi.single y 1)
    have hev (q : Words l → E) : (∑ y, c y * q y) = φ q := by
      have hexp : (∑ y, q y • (Pi.single y 1 : Words l → E)) = q := by
        funext t
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        _ = ∑ y, φ (q y • Pi.single y 1) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [map_smul, smul_eq_mul, mul_comm]
        _ = _ := by rw [← map_sum, hexp]
    have hzero : ∀ x : A → Vec E, (∀ a, norm3 C (x a) ≠ 0) →
        (∑ y, c y * word l (fun a => grad C (x a)) y) = 0 := by
      intro x hx
      rw [hev]
      have hm : S.mkQ (word l (fun a => grad C (x a))) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (hgrad x hx)
      rw [show φ = ψ.comp S.mkQ from rfl, LinearMap.comp_apply, hm, map_zero]
    have ht := hdense c hzero w
    rw [hev] at ht
    exact one_ne_zero (hψ.symm.trans ht)
  have hspan' : Submodule.span E (Set.range (word (E := E) l)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact hword w
  have hlift (q : Words l → E) (hq : q ∈ S) : liftable q := by
    unfold S at hq
    induction hq using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, fun _ _ => rfl, fun _ => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,ia,ha⟩ := hu
      obtain ⟨b,ib,hb⟩ := hv
      refine ⟨a+b, ?_, ?_⟩
      · intro x p
        simp only [Pi.add_apply, ia, ib]
      · intro y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb]
    | smul r u _ hu =>
      obtain ⟨a,ia,ha⟩ := hu
      refine ⟨r • a, ?_, ?_⟩
      · intro x p
        simp only [Pi.smul_apply, ia]
      · intro y
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha]
  exact hlift z (hspan' (hspan z hz))

open CompanionCube in
private theorem syFinish : (by
  classical
  exact
    ∀ (E A : Type) [Field E] [CharZero E] [Fintype A] (l : A → ℕ)
      (t : ℕ) (X : Type),
      let Y := Words l
      let H := Fin t → X → E
      let D := Fin t → Y → E
      ∀ (sym : H → Prop) (contract : H → D),
      (∀ z : D, (∀ (i : Fin t) (y : Y) (p : ∀ a, Equiv.Perm (Fin (l a))),
        z i (fun a j => y a (p a j)) = z i y) → ∃ h, sym h ∧ contract h = z) →
      ∀ (P G : Type) [AddCommGroup P] [Module E P] [FiniteDimensional E P]
        [AddCommGroup G] [Module E G]
        (ev : H →ₗ[E] P) (sp : P →ₗ[E] G) (sep : H →ₗ[E] G) (ret : G →ₗ[E] D),
        (∀ h, (sym h → sp (ev h) = sep h)) →
        (∀ h, ret (sep h) = contract h) →
        ((∀ a, l a ≤ 1) → Module.finrank E P = t * 27^(∑ a, l a)) →
        (∀ h, (sym h → ev h = 0 → contract h = 0)) ∧
        ((∀ a, l a ≤ 1) →
          (∀ h, (sym h → (ev h = 0 ↔ contract h = 0))) ∧
          ∀ p : P, ∃ h, sym h ∧ ev h = p)) := by

  classical
  intro E A _ _ _ l t X Y H D sym contract hc P G _ _ _ _ _ ev sp sep ret hs hr hdim
  let F := ret.comp sp
  have hf (h : H) (hh : sym h) : F (ev h) = contract h := by
    rw [LinearMap.comp_apply, hs h hh, hr]
  have hz (h : H) (hh : sym h) (he : ev h = 0) : contract h = 0 := by
    rw [← hf h hh, he, map_zero]
  refine ⟨hz, ?_⟩
  intro hl
  have hlift (z : D) : ∃ h, sym h ∧ contract h = z := by
    apply hc
    intro i y p
    have hfix (a : A) (j : Fin (l a)) : p a j = j := by
      apply Fin.ext
      have := hl a
      have := (p a j).isLt
      omega
    simp only [hfix]
  have hsur : Function.Surjective F := by
    intro z
    obtain ⟨h, hh, he⟩ := hlift z
    exact ⟨ev h, (hf h hh).trans he⟩
  have hcard : Fintype.card Y = 27 ^ (∑ a, l a) := by
    dsimp only [Y, Words, U]
    rw [Fintype.card_pi]
    simp only [Fintype.card_pi_const, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  have heq : Module.finrank E P = Module.finrank E D := by
    rw [hdim hl]
    dsimp only [D]
    rw [Module.finrank_pi_fintype]
    simp [hcard]
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsur
  constructor
  · intro h hh
    refine ⟨hz h hh, fun he => hinj ?_⟩
    rw [hf h hh, he, map_zero]
  · intro p
    obtain ⟨h, hh, he⟩ := hlift (F p)
    exact ⟨h, hh, hinj ((hf h hh).trans he)⟩

theorem Conjectures.LanglandsBridges.SymmetricCompanionCubicContractions : (by
  classical
  exact
    ∀ (E A : Type) [Field E] [CharZero E] [IsAlgClosed E] [Fintype A]
      (r l : A → ℕ) (t : ℕ), (∀ a, 1 ≤ r a ∧ l a ≤ r a) →
      let U := Fin 27
      let C := fun i j k : U =>
        let u := min i (min j k)
        let v := max i (max j k)
        let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
        if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
          3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : E)
        else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
          3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0
      ∀ (scale : A → E), (∀ a, scale a ≠ 0) →
      let X := (a : A) → (Fin (r a - l a) → Fin 3 → U) × (Fin (l a) → Fin 2 → U)
      let Y := (a : A) → Fin (l a) → U
      let I := fun a : A => ((Fin (r a - l a) × Fin 3) ⊕ (Fin (l a) × Fin 2))
      let read := fun (x : X) (a : A) (i : I a) => Sum.elim
        (fun p => (x a).1 p.1 p.2) (fun p => (x a).2 p.1 p.2) i
      let perm := fun (x : X) (p : ∀ a, Equiv.Perm (I a)) =>
        (fun a => ((fun j i => read x a (p a (Sum.inl (j,i)))),
         (fun j i => read x a (p a (Sum.inr (j,i))))) : X)
      let H := Fin t → X → E
      let D := Fin t → Y → E
      let sym := fun h : H => ∀ i x p, h i (perm x p) = h i x
      let out := fun h : D => ∀ (i : Fin t) (y : Y) (p : ∀ a, Equiv.Perm (Fin (l a))),
        h i (fun a j => y a (p a j)) = h i y
      let f := fun (x : X) (y : Y) => ∏ a : A,
        (∏ j, scale a * C ((x a).1 j 0) ((x a).1 j 1) ((x a).1 j 2)) *
        (∏ j, scale a * C ((x a).2 j 0) ((x a).2 j 1) (y a j))
      let contract := fun (h : H) (i : Fin t) (y : Y) => ∑ x : X, h i x * f x y
      (∀ h, (sym h → out (contract h))) ∧
      (∀ z, (out z → ∃ h, sym h ∧ contract h = z)) ∧
      ∀ (P G : Type) [AddCommGroup P] [Module E P] [FiniteDimensional E P]
        [AddCommGroup G] [Module E G]
        (ev : H →ₗ[E] P) (sp : P →ₗ[E] G) (sep : H →ₗ[E] G) (ret : G →ₗ[E] D),
        (∀ h, (sym h → sp (ev h) = sep h)) →
        (∀ h, ret (sep h) = contract h) →
        ((∀ a, l a ≤ 1) → Module.finrank E P = t * 27^(∑ a, l a)) →
        (∀ h, (sym h → ev h = 0 → contract h = 0)) ∧
        ((∀ a, l a ≤ 1) →
          (∀ h, (sym h → (ev h = 0 ↔ contract h = 0))) ∧
          ∀ p : P, ∃ h, sym h ∧ ev h = p)) := by
  classical
  intro E A _ _ _ _ r l t _ U C scale hs X Y I read perm H D sym out f contract
  obtain ⟨p, hp, hd⟩ := syRegular E
  obtain ⟨ho, hw⟩ := syContract E A r l C scale
  have hlift : ∀ z, out z → ∃ h, sym h ∧ contract h = z := by
    intro z hz
    have ha := syReach l (fun a => r a - l a) C scale hs perm f
      (sySpan l) (CompanionCube.syDense l C p hp hd) hw
    choose h hh he using fun i => ha (z i) (hz i)
    exact ⟨h, hh, funext fun i => funext (he i)⟩
  exact ⟨fun h hh i => ho (h i) (hh i), hlift, syFinish E A l t X sym contract hlift⟩
