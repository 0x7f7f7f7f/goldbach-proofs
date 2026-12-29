import Mathlib

section
namespace Mix56

abbrev W (d m : ℕ) := Fin m → Fin d
abbrev H (K : Type) (d f v : ℕ) := W d f × W d v → K

variable {K : Type} [Field K] {d f v : ℕ}

noncomputable def powMat (m : ℕ) (g : Matrix (Fin d) (Fin d) K) : Matrix (W d m) (W d m) K :=
  Matrix.of fun x y => ∏ i, g (x i) (y i)

noncomputable def act (g h : Matrix (Fin d) (Fin d) K) (z : H K d f v) : H K d f v :=
  fun x => ∑ y, z y * (∏ i, g (x.1 i) (y.1 i)) * (∏ i, h (y.2 i) (x.2 i))

def neg (x : W d f × W d v) : Prop := ∃ j : Fin d,
  (Finset.univ.filter (fun i => x.1 i = j)).card <
    (Finset.univ.filter (fun i => x.2 i = j)).card

def core (K : Type) [Field K] (d f v : ℕ) : Set (H K d f v) :=
  {z | ∀ g h : Matrix (Fin d) (Fin d) K, g * h = 1 → h * g = 1 →
    ∀ x : W d f × W d v, neg x → act g h z x = 0}

noncomputable def ins (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (p : Fin v ↪ Fin f) (z : W d (f-v) → K) : H K d f v :=
  fun x => if (∀ j, x.1 (p j) = x.2 j) then z (x.1 ∘ skip p) else 0

noncomputable def combine (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (z : (Fin v ↪ Fin f) → W d (f-v) → K) : H K d f v := ∑ p, ins skip p (z p)

noncomputable def permMat (K : Type) [Field K] (d : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix (W d m) (W d m) K :=
  Matrix.of fun x y => if x ∘ σ = y then 1 else 0

end Mix56
end

section
namespace Mix56
variable {K : Type} [Field K] {d f v : ℕ}

theorem powMat_mul (m : ℕ) (g h : Matrix (Fin d) (Fin d) K) :
    powMat m (g*h) = powMat m g * powMat m h := by
  ext x y
  simp only [powMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

theorem powMat_one (K : Type) [Field K] (d m : ℕ) :
    powMat m (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  ext x y
  simp only [powMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hx : x = y
  · simp [hx]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    rw [ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

noncomputable def flat (z : H K d f v) : Matrix (W d f) (W d v) K :=
  Matrix.of fun x y => z (x,y)

omit [Field K] in
theorem flat_inj : Function.Injective (flat (K := K) (d := d) (f := f) (v := v)) := by
  intro z t h
  funext x
  exact congrArg (fun A => A x.1 x.2) h

theorem flat_act (g h : Matrix (Fin d) (Fin d) K) (z : H K d f v) :
    flat (act g h z) = powMat f g * flat z * powMat v h := by
  rw [Matrix.mul_assoc]
  ext a b
  simp only [flat, act, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    powMat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem act_mul (g h g' h' : Matrix (Fin d) (Fin d) K) (z : H K d f v) :
    act (g*g') (h'*h) z = act g h (act g' h' z) := by
  apply flat_inj
  simp only [flat_act, powMat_mul, Matrix.mul_assoc]

theorem act_one (z : H K d f v) : act 1 1 z = z := by
  apply flat_inj
  rw [flat_act,powMat_one,powMat_one,Matrix.one_mul, Matrix.mul_one]

noncomputable def combineL (K : Type) [Field K] (d : ℕ) {f v : ℕ}
    (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f)) :
    ((Fin v ↪ Fin f) → W d (f-v) → K) →ₗ[K] H K d f v where
  toFun := combine skip
  map_add' := by
    intro a b
    unfold combine
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    funext x
    simp [ins,ite_add_ite]
  map_smul' := by
    intro c a
    change combine skip (c • a) = c • combine skip a
    unfold combine
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    funext x
    simp [ins,mul_ite]

end Mix56
end

section
namespace Mix56
open MvPolynomial

noncomputable def δ (K : Type) [Field K] (d : ℕ) : MvPolynomial (Fin d × Fin d) K :=
  (Matrix.of fun i j : Fin d ↦ (X (i,j) : MvPolynomial _ K)).det

theorem eval_δ {K : Type} [Field K] {d : ℕ} (g : Matrix (Fin d) (Fin d) K) :
    eval (fun z : Fin d × Fin d ↦ g z.1 z.2) (δ K d) = g.det := by
  unfold δ
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

set_option maxHeartbeats 650000 in
theorem density {K : Type} [Field K] [CharZero K] {d : ℕ}
    (P : MvPolynomial (Fin d × Fin d) K)
    (hp : ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g →
      eval (fun z => g z.1 z.2) P = 0) : P = 0 := by
  have hd : δ K d ≠ 0 := by
    intro h
    have he := eval_δ (1 : Matrix (Fin d) (Fin d) K)
    rw [h,map_zero,Matrix.det_one] at he
    exact zero_ne_one he
  apply (mul_eq_zero.mp (show P * δ K d = 0 from ?_)).resolve_right hd
  apply MvPolynomial.funext
  intro x
  let g := Matrix.of fun i j => x (i,j)
  have h : x = (fun z : Fin d × Fin d => g z.1 z.2) := by rfl
  rw [map_mul, map_zero, h, eval_δ]
  by_cases hg : g.det = 0
  · rw [hg,mul_zero]
  · rw [hp g ((Matrix.isUnit_iff_isUnit_det g).mpr (isUnit_iff_ne_zero.mpr hg)), zero_mul]

end Mix56
end

section
namespace Mix56

theorem grid {K ι : Type} [Field K] [CharZero K] [DecidableEq ι]
    (D : MvPolynomial ι K) (b : ι → K) (hb : MvPolynomial.eval b D ≠ 0)
    (i : ι) (N : ℕ) :
    ∃ (a : Fin (N+1) → K) (L : Fin (N+1) → MvPolynomial ι K),
      (∀ j, MvPolynomial.eval (Function.update b i (a j)) D ≠ 0) ∧
      ∀ (p : Polynomial K), p.natDegree ≤ N → ∀ x : ι → K,
        p.eval (x i) = ∑ j, (MvPolynomial.eval x (L j)) * p.eval (a j) := by
  classical
  let y := Function.update (Polynomial.C ∘ b) i Polynomial.X
  let q := MvPolynomial.eval₂ Polynomial.C y D
  have hq (z : K) : q.eval z = MvPolynomial.eval (Function.update b i z) D := by
    change Polynomial.evalRingHom z (MvPolynomial.eval₂ Polynomial.C y D) = _
    have hC : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id K := by
      ext x
      simp
    have hy : Polynomial.evalRingHom z ∘ y = Function.update b i z := by
      funext j
      by_cases h : j = i
      · subst j
        simp [y]
      · simp [y, Function.update_of_ne h]
    rw [MvPolynomial.eval₂_comp_left, hC, hy, MvPolynomial.eval₂_id]
  have hn : q ≠ 0 := by
    intro h
    have he := hq (b i)
    rw [h, Polynomial.eval_zero, Function.update_eq_self] at he
    exact hb he.symm
  let E := Set.Infinite.natEmbedding _ (Polynomial.finite_setOfPred_isRoot hn).infinite_compl
  let a (j : Fin (N+1)) : K := (E j.val).val
  have ha : Function.Injective a := by
    intro j l h
    exact Fin.ext (E.injective (Subtype.ext h))
  let L (j : Fin (N+1)) : MvPolynomial ι K :=
    (Lagrange.basis Finset.univ a j).eval₂ MvPolynomial.C (MvPolynomial.X i)
  refine ⟨a, L, ?_, ?_⟩
  · intro j
    rw [← hq]
    exact (E j.val).property
  · intro p hp x
    have hd : p.degree < (↑(Finset.univ : Finset (Fin (N+1))).card : WithBot ℕ) := by
      apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      rw [Finset.card_univ, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
    have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id K := by
      ext y
      simp
    have hL (j) : MvPolynomial.eval x (L j) = (Lagrange.basis Finset.univ a j).eval (x i) := by
      unfold L
      rw [Polynomial.hom_eval₂, hC, MvPolynomial.eval_X]
      rfl
    have hi := congrArg (Polynomial.eval (x i)) (Lagrange.eq_interpolate ha.injOn hd)
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hi
    refine hi.trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hL, mul_comm]

end Mix56
end

section
namespace Mix56

open MvPolynomial
variable {K ι : Type} [Field K] [CharZero K] [DecidableEq ι]

noncomputable def pin (i : ι) (a : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (Function.update X i (C a))

omit [CharZero K] in
theorem pin_eval (x : ι → K) (i : ι) (a : K) (p : MvPolynomial ι K) :
    eval x (pin i a p) = eval (Function.update x i a) p := by
  have h : (aeval x).comp (pin i a) = aeval (Function.update x i a) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [pin]
    · simp [pin,hj]
  exact DFunLike.congr_fun h p

omit [CharZero K] in
theorem patch (D : MvPolynomial ι K) (F : (ι → K) → K) (N : ℕ)
    (hs : ∀ b, eval b D ≠ 0 → ∀ i : ι,
      ∃ p : Polynomial K, p.natDegree ≤ N ∧ ∀ t : K, eval (Function.update b i t) D ≠ 0 →
        p.eval t = F (Function.update b i t))
    (gr : ∀ b : ι → K, eval b D ≠ 0 → ∀ i : ι,
      ∃ (a : Fin (N+1) → K) (L : Fin (N+1) → MvPolynomial ι K),
        (∀ j, eval (Function.update b i (a j)) D ≠ 0) ∧ ∀ (p : Polynomial K),
          p.natDegree ≤ N → ∀ x : ι → K, p.eval (x i) = ∑ j, eval x (L j) * p.eval (a j))
    (s : Finset ι) (b : ι → K) (hb : eval b D ≠ 0) :
    ∃ P Q : MvPolynomial ι K, eval b Q ≠ 0 ∧ ∀ x : ι → K,
      (∀ i ∉ s, x i = b i) → eval x Q ≠ 0 → eval x D ≠ 0 ∧ eval x P = F x := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨C (F b),1,by simp,?_⟩
    intro x hx _
    have he : x = b := funext fun i ↦ hx i (by simp)
    subst x
    exact ⟨hb,eval_C _⟩
  | @insert i s _ ih =>
    obtain ⟨a,L,ha,hL⟩ := gr b hb i
    choose P Q hQ hP using fun j ↦ ih _ (ha j)
    refine ⟨∑ j, L j * pin i (a j) (P j), D * ∏ j, pin i (a j) (Q j), ?_, ?_⟩
    · rw [map_mul,map_prod]
      exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by rw [pin_eval]; exact hQ j))
    intro x hx hxQ
    rw [map_mul,map_prod] at hxQ
    obtain ⟨hxD,hq⟩ := mul_ne_zero_iff.mp hxQ
    have hp (j : Fin (N+1)) := hP j (Function.update x i (a j)) (by
      intro u hu
      by_cases h : u = i
      · subst u; simp
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact hx u (by simp [h,hu])) (by
      rw [← pin_eval]
      exact Finset.prod_ne_zero_iff.mp hq j (Finset.mem_univ _))
    refine ⟨hxD,?_⟩
    obtain ⟨p,hdeg,hpe⟩ := hs x hxD i
    have he : p.eval (x i) = F x := by simpa using hpe (x i) (by simpa)
    rw [← he, hL p hdeg x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, pin_eval, (hp j).2, hpe _ (hp j).1]

omit [DecidableEq ι] in
theorem glue {F : (ι → K) → K} {D : MvPolynomial ι K}
    (b : ι → K) (hb : eval b D ≠ 0)
    (h : ∀ a, eval a D ≠ 0 → ∃ P Q : MvPolynomial ι K, eval a Q ≠ 0 ∧
      ∀ x, eval x Q ≠ 0 → eval x P = F x) :
    ∃ P : MvPolynomial ι K, ∀ x, eval x D ≠ 0 → eval x P = F x := by
  obtain ⟨P,Q,hQ,hP⟩ := h b hb
  refine ⟨P,?_⟩
  intro a ha
  obtain ⟨R,S,hS,hR⟩ := h a ha
  have he : (P-R) * (Q*S) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_mul, map_sub, map_zero]
    by_cases hq : eval x Q = 0
    · rw [hq, zero_mul, mul_zero]
    by_cases hs : eval x S = 0
    · rw [hs,mul_zero,mul_zero]
    rw [hP x hq,hR x hs,sub_self,zero_mul]
  have hne : Q*S ≠ 0 := mul_ne_zero (fun e ↦ hQ (by rw [e,map_zero]))
    (fun e ↦ hS (by rw [e,map_zero]))
  rw [sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne), hR a hS]

end Mix56
end

section
namespace Mix56
open Polynomial

variable {K : Type} [Field K] {d f v : ℕ}

private noncomputable def delta (i : Fin d) (q : K) :=
  Matrix.diagonal fun j => if j = i then q else 1

private def wt {m : ℕ} (i : Fin d) (a : W d m) :=
  (Finset.univ.filter fun l => a l = i).card

private theorem prod_delta {m : ℕ} (i : Fin d) (q : K) (a : W d m) :
    (∏ l, delta i q (a l) (a l)) = q ^ wt i a := by
  simp only [delta, Matrix.diagonal_apply_eq, ← Finset.prod_filter, Finset.prod_const, wt]

private theorem act_delta (i : Fin d) (q : K) (hq : q ≠ 0)
    (y : H K d f v) (hy : ∀ a, neg a → y a = 0) (x : W d f × W d v) :
    act (delta i q) (delta i q⁻¹) y x = y x * q ^ (wt i x.1 - wt i x.2) := by
  unfold act
  rw [Finset.sum_eq_single x]
  · rw [prod_delta, prod_delta, mul_assoc, inv_pow]
    by_cases hw : wt i x.2 ≤ wt i x.1
    · rw [pow_sub₀ q hq hw]
    · rw [hy x ⟨i, lt_of_not_ge hw⟩, zero_mul, zero_mul]
  · intro a _ ha
    by_cases h : a.1 = x.1
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp (show a.2 ≠ x.2 from
        fun he => ha (Prod.ext h he))
      rw [Finset.prod_eq_zero (Finset.mem_univ l)
        (show delta i q⁻¹ (a.2 l) (x.2 l) = 0 from Matrix.diagonal_apply_ne _ hl), mul_zero]
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ l)
        (show delta i q (x.1 l) (a.1 l) = 0 from Matrix.diagonal_apply_ne _ hl.symm),
        mul_zero, zero_mul]
  · simp

private theorem line_factor (g : Matrix (Fin d) (Fin d) K) (hg : g.det ≠ 0)
    (i j : Fin d) :
    ∃ (R : Matrix (Fin d) (Fin d) K) (b : K), R * R = 0 ∧
      ∀ t : K, (1 + t • R) * delta i (1 + t * b) * g = g + Matrix.single i j t := by
  let R := Matrix.of fun a b : Fin d => if a = i ∧ b ≠ i then g⁻¹ j b else 0
  refine ⟨R, g⁻¹ j i, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = i <;> simp [R, hl]
  · intro t
    have h : (1 + t • R) * delta i (1 + t * g⁻¹ j i) =
        1 + Matrix.single i j t * g⁻¹ := by
      ext a b
      rw [delta, Matrix.mul_diagonal]
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b
          simp [R]
        · simp [R, hb, Ne.symm hb]
      · rw [Matrix.add_apply, Matrix.add_apply, Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]
        by_cases hb : b = i
        · subst b
          simp [R, ha]
        · simp [R, ha, hb]
    rw [h, add_mul, one_mul, Matrix.nonsing_inv_mul_cancel_right g _ (isUnit_iff_ne_zero.mpr hg)]

private theorem delta_inv (i : Fin d) (q : K) (hq : q ≠ 0) :
    delta i q * delta i q⁻¹ = 1 := by
  rw [delta, delta, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases ha : a = i <;> simp [ha, Matrix.diagonal_apply, Matrix.one_apply, hq]

private theorem shear_inv (R : Matrix (Fin d) (Fin d) K) (hR : R * R = 0) (t : K) :
    (1 + t • R) * (1 + t • (-R)) = 1 := by
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, mul_neg, hR]
  simp

private noncomputable def linP (a b : K) : K[X] := C a + X * C b

private theorem deg_linP (a b : K) : (linP a b).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_mul_le.trans (by simp))

private theorem eval_linP (a b t : K) : (linP a b).eval t = a + t * b := by
  simp only [linP, eval_add, eval_mul, eval_X, eval_C]

private theorem deg_prod_linP {m : ℕ} (a b : Fin m → K) :
    (∏ l, linP (a l) (b l)).natDegree ≤ m := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun l _ => deg_linP (a l) (b l)
    _ = m := by simp

private theorem orbit_poly (R : Matrix (Fin d) (Fin d) K) (i : Fin d)
    (b : K) (y : H K d f v) (hy : ∀ a, neg a → y a = 0) (x : W d f × W d v) :
    ∃ p : K[X], p.natDegree ≤ 2*f+v ∧ ∀ t : K, 1 + t * b ≠ 0 →
      p.eval t = act (1 + t • R) (1 + t • (-R))
        (act (delta i (1+t*b)) (delta i (1+t*b)⁻¹) y) x := by
  let I : Matrix (Fin d) (Fin d) K := 1
  refine ⟨∑ a : W d f × W d v,
      C (y a) * (linP 1 b) ^ (wt i a.1 - wt i a.2) *
      (∏ l, linP (I (x.1 l) (a.1 l)) (R (x.1 l) (a.1 l))) *
      (∏ l, linP (I (a.2 l) (x.2 l)) ((-R) (a.2 l) (x.2 l))), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    rw [two_mul]
    refine natDegree_mul_le_of_le (natDegree_mul_le_of_le ?_ (deg_prod_linP _ _))
      (deg_prod_linP _ _)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ (deg_linP _ _)).trans ?_)
    rw [Nat.mul_one]
    exact le_trans (Nat.sub_le _ _) (by
      unfold wt
      exact (Finset.card_filter_le _ _).trans (by simp))
  · intro t ht
    rw [act]
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_C, eval_prod, eval_linP,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, I]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [act_delta i _ ht y hy a]

theorem line {z : H K d f v} (hz : z ∈ core K d f v) (g : Matrix (Fin d) (Fin d) K)
    (hg : g.det ≠ 0) (i j : Fin d) (x : W d f × W d v) :
    ∃ p : Polynomial K, p.natDegree ≤ 2*f+v ∧ ∀ t : K, (g + Matrix.single i j t).det ≠ 0 →
      p.eval t = act (g + Matrix.single i j t) (g + Matrix.single i j t)⁻¹ z x := by
  obtain ⟨R, b, hR, hfac⟩ := line_factor g hg i j
  have hgg := Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg)
  have hgg' := Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg)
  obtain ⟨p, hd, hp⟩ := orbit_poly R i b (act g g⁻¹ z) (hz g g⁻¹ hgg hgg') x
  refine ⟨p, hd, fun t ht => ?_⟩
  rw [← hfac] at ht ⊢
  have hq : 1 + t * b ≠ 0 := by
    intro h
    have hz' : (delta i (1+t*b)).det = 0 := by
      rw [delta, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h)
    exact ht (by rw [Matrix.det_mul, Matrix.det_mul, hz', mul_zero, zero_mul])
  have hinv : ((1 + t • R) * delta i (1+t*b) * g)⁻¹ =
      g⁻¹ * (delta i (1+t*b)⁻¹ * (1 + t • (-R))) := by
    apply Matrix.inv_eq_right_inv
    rw [← mul_assoc, mul_assoc _ g g⁻¹, hgg, mul_one, mul_assoc,
      ← mul_assoc (delta i _), delta_inv _ _ hq, one_mul, shear_inv _ hR]
  rw [hinv, act_mul, act_mul, hp t hq]

end Mix56
end

section
namespace Mix56
open Polynomial

theorem slice {K : Type} [Field K] {d f v : ℕ} {z : H K d f v}
    (hz : z ∈ core K d f v) (x : W d f × W d v) (b : Fin d × Fin d → K)
    (hb : MvPolynomial.eval b (δ K d) ≠ 0) (i : Fin d × Fin d) :
    ∃ p : Polynomial K, p.natDegree ≤ 2*f+v ∧ ∀ t : K,
      MvPolynomial.eval (Function.update b i t) (δ K d) ≠ 0 →
      p.eval t = (let g := Matrix.of fun a c : Fin d => Function.update b i t (a,c)
                  act g g⁻¹ z x) := by
  let g := Matrix.of fun a c : Fin d => b (a,c)
  have hg : g.det ≠ 0 := by rw [← eval_δ]; exact hb
  obtain ⟨p, hp, he⟩ := line hz g hg i.1 i.2 x
  refine ⟨p.comp (X - C (b i)), ?_, fun t ht => ?_⟩
  · exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le _)).trans
      (by simpa using hp))
  · let u := Matrix.of fun a c : Fin d => Function.update b i t (a,c)
    have hu : u.det ≠ 0 := by rw [← eval_δ]; exact ht
    have hm : g + Matrix.single i.1 i.2 (t - b i) = u := by
      ext a c
      by_cases h : (a,c) = i
      · subst i
        simp [g, u, add_sub_cancel]
      · have h' : ¬ (i.1 = a ∧ i.2 = c) := fun hl => h (Prod.ext hl.1.symm hl.2.symm)
        simp [g, u, h', Function.update_of_ne h]
    rw [eval_comp, eval_sub, eval_X, eval_C, he _ (by rw [hm]; exact hu), hm]

theorem scale_act {K : Type} [Field K] {d f v : ℕ} (hv : v < f)
    (g : Matrix (Fin d) (Fin d) K) (hg : IsUnit g) (z : H K d f v) (t : K)
    (ht : t ≠ 0) (x : W d f × W d v) :
    act (t • g) (t • g)⁻¹ z x = t^(f-v) * act g g⁻¹ z x := by
  have hi : (t • g)⁻¹ = t⁻¹ • g⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]
    exact Matrix.mul_nonsing_inv g ((Matrix.isUnit_iff_isUnit_det g).mp hg)
  rw [hi, pow_sub₀ t ht hv.le, act, act, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow]
  ring

end Mix56
end

section
namespace Mix56

open MvPolynomial

variable {K : Type} [Field K] {d q : ℕ}

private theorem mon_entry (s : (Fin d × Fin d) →₀ ℕ) (hs : (∑ i, s i) = q) :
    ∃ L : Matrix (W d q) (W d q) K →ₗ[K] K,
      ∀ g : Matrix (Fin d) (Fin d) K,
      L (powMat q g) = ∏ i : Fin d × Fin d, g i.1 i.2 ^ s i := by
  let e : Fin q ≃ (Σ i, Fin (s i)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin, hs])
  let x := fun l => (e l).1.1
  let y := fun l => (e l).1.2
  refine ⟨{ toFun := fun m => m x y
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }, ?_⟩
  intro g
  refine (e.prod_comp (fun p => g p.1.1 p.1.2)).trans ?_
  rw [Fintype.prod_sigma]
  simp

theorem hom {K : Type} [Field K] [CharZero K] {d q : ℕ} (P : MvPolynomial (Fin d × Fin d) K)
    (h : ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → ∀ t : K, t ≠ 0 →
      MvPolynomial.eval (fun z => (t • g) z.1 z.2) P =
      t^q * MvPolynomial.eval (fun z => g z.1 z.2) P) :
    ∃ L : Matrix (W d q) (W d q) K →ₗ[K] K, ∀ g : Matrix (Fin d) (Fin d) K,
      IsUnit g → L (powMat q g) = MvPolynomial.eval (fun z => g z.1 z.2) P := by
  let Q := ∑ s ∈ P.support, monomial s (((2 : K)^(∑ i, s i) - 2^q) * P.coeff s)
  have hQ : Q = 0 := by
    apply density
    intro g hg
    have hh := sub_eq_zero.mpr (h g hg 2 (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)))
    refine Eq.trans ?_ hh
    conv_rhs => rw [eval_eq', eval_eq']
    simp only [Q, map_sum, eval_monomial, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  have hd (s : ↥P.support) : (∑ i, s.val i) = q := by
    have he := congrArg (fun F : MvPolynomial (Fin d × Fin d) K => F.coeff s.val) hQ
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', s.property,
      ite_true, AddMonoidAlgebra.coeff_zero] at he
    have hpow := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (mem_support_iff.mp s.property))
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    exact_mod_cast hpow
  choose L hL using fun s : ↥P.support => mon_entry (K := K) s.val (hd s)
  refine ⟨∑ s ∈ P.support.attach, P.coeff s.val • L s, ?_⟩
  intro g _
  rw [eval_eq', ← Finset.sum_attach P.support]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hL]

end Mix56
end

section
namespace Mix56
open MvPolynomial
variable {K : Type} [Field K] [CharZero K] {d f v : ℕ}

theorem poly_orbit {z : H K d f v} (hz : z ∈ core K d f v) (x : W d f × W d v) :
    ∃ P : MvPolynomial (Fin d × Fin d) K, ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g →
      eval (fun t => g t.1 t.2) P = act g g⁻¹ z x := by
  let D := δ K d
  let F : (Fin d × Fin d → K) → K := fun b =>
    let g := Matrix.of fun i j : Fin d => b (i,j)
    act g g⁻¹ z x
  let b₀ : Fin d × Fin d → K := fun t => (1 : Matrix (Fin d) (Fin d) K) t.1 t.2
  have hb₀ : eval b₀ D ≠ 0 := by
    unfold b₀ D
    rw [eval_δ, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨P,hP⟩ := glue (F := F) b₀ hb₀ (by
    intro b hb
    obtain ⟨P,Q,hQ,hP⟩ := patch D F (2*f+v) (slice hz x)
      (fun c hc i => grid D c hc i (2*f+v)) Finset.univ b hb
    exact ⟨P,Q,hQ,fun t ht => (hP t (by simp) ht).2⟩)
  refine ⟨P, fun g hg => hP (fun t => g t.1 t.2) ?_⟩
  rw [show D = δ K d from rfl,eval_δ]
  exact ((Matrix.isUnit_iff_isUnit_det g).mp hg).ne_zero

theorem orbit (hv : v < f) {z : H K d f v} (hz : z ∈ core K d f v) :
    ∃ L : Matrix (W d (f-v)) (W d (f-v)) K →ₗ[K] H K d f v,
      ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → L (powMat (f-v) g) = act g g⁻¹ z := by
  have hh (x : W d f × W d v) : ∃ L : Matrix (W d (f-v)) (W d (f-v)) K →ₗ[K] K,
      ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → L (powMat (f-v) g) = act g g⁻¹ z x := by
    obtain ⟨P,hP⟩ := poly_orbit hz x
    obtain ⟨L,hL⟩ := hom (q := f-v) P (by
      intro g hg t ht
      have htg : IsUnit (t • g) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
        exact (isUnit_iff_ne_zero.mpr ht).pow _ |>.mul ((Matrix.isUnit_iff_isUnit_det _).mp hg)
      rw [hP g hg,hP _ htg,scale_act hv g hg z t ht x])
    exact ⟨L, fun g hg => (hL g hg).trans (hP g hg)⟩
  choose L hL using hh
  exact ⟨LinearMap.pi L, fun g hg ↦ funext (fun x ↦ hL x g hg)⟩

end Mix56
end

section
namespace Mix56

section MatrixBlocks

variable {K I G : Type} [Field K] [Fintype I] [DecidableEq I]

private theorem expand_col (D : Matrix I I K) (y j : I) :
    D * Matrix.single y j 1 = ∑ z, D z y • Matrix.single z j 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : b = j
  · subst b
    simp [Matrix.single_apply]
  · simp [Matrix.mul_single_apply_of_ne, h, Ne.symm h]

private theorem block_comm (r : G → Matrix I I K) (A : Matrix I I K)
    (hc : ∀ B : Matrix I I K, (∀ g, B * r g = r g * B) → A * B = B * A)
    (P : Matrix I I K →ₗ[K] Matrix I I K) (hP : ∀ g X, P (r g * X) = r g * P X) :
    P A = A * P 1 := by
  let B (i j : I) := Matrix.of fun x y => P (Matrix.single y j 1) x i
  have hB (i j x y : I) (D : Matrix I I K) :
      (B i j * D) x y = P (D * Matrix.single y j 1) x i := by
    rw [Matrix.mul_apply, expand_col, map_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hB' (i j x y : I) (D : Matrix I I K) :
      (D * B i j) x y = (D * P (Matrix.single y j 1)) x i := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hblock (i j : I) : A * B i j = B i j * A := by
    apply hc
    intro g
    ext x y
    rw [hB, hB', hP]
  have hsingle (j : I) : P (A * Matrix.single j j 1) = A * P (Matrix.single j j 1) := by
    ext x i
    rw [← hB, ← hB', hblock]
  calc
    P A = P (A * (∑ j : I, Matrix.single j j 1)) := by rw [Matrix.sum_single_one, mul_one]
    _ = _ := by rw [Finset.mul_sum, map_sum]; simp_rw [hsingle]; rw [← Finset.mul_sum,
      ← map_sum, Matrix.sum_single_one]

private theorem matrix_double [Group G] [Fintype G] [CharZero K]
    (r : G →* Matrix I I K) (A : Matrix I I K)
    (hc : ∀ B : Matrix I I K, (∀ g, B * r g = r g * B) → A * B = B * A) :
    A ∈ Submodule.span K (Set.range r) := by
  let S := Submodule.span K (Set.range r)
  obtain ⟨T, hT⟩ := S.exists_isCompl
  let P := S.projection T hT
  have hleft (g : G) {X : Matrix I I K} (hX : X ∈ S) : r g * X ∈ S := by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rw [← map_mul]
      exact Submodule.subset_span (Set.mem_range_self (g*y))
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact S.smul_mem _ hx
  let Q : Matrix I I K →ₗ[K] Matrix I I K :=
    { toFun := fun X => ∑ g : G, r g * P (r g⁻¹ * X)
      map_add' := by intros; simp only [mul_add, map_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, map_smul,
        Finset.smul_sum] }
  have hQ (X : Matrix I I K) : Q X = ∑ g : G, r g * P (r g⁻¹ * X) := rfl
  have hmem : Q A ∈ S := by
    rw [hQ]
    exact S.sum_mem fun g _ => hleft g (Submodule.projection_apply_mem hT _)
  have hcomm (a : G) (X : Matrix I I K) : Q (r a * X) = r a * Q X := by
    rw [hQ, hQ, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft a)
      (fun g => r g * P (r g⁻¹ * (r a * X)))]
    apply Finset.sum_congr rfl
    intro g _
    change r (a*g) * P (r (a*g)⁻¹ * (r a * X)) = _
    rw [← mul_assoc (r (a*g)⁻¹), ← map_mul, mul_inv_rev, mul_assoc g⁻¹, inv_mul_cancel,
      mul_one, map_mul, mul_assoc]
  have h1 : Q 1 = (Fintype.card G : K) • (1 : Matrix I I K) := by
    have hproj (g : G) : P (r g) = r g :=
      Submodule.projection_apply_of_mem_left hT (Submodule.subset_span (Set.mem_range_self g))
    rw [hQ]
    simp only [mul_one, hproj, ← map_mul, mul_inv_cancel, map_one, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [block_comm r A hc Q hcomm, h1, mul_smul_comm, mul_one] at hmem
  exact (S.smul_mem_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hmem

end MatrixBlocks

theorem double {K : Type} [Field K] [CharZero K] {d m : ℕ}
    (A : Matrix (W d m) (W d m) K)
    (hc : ∀ B : Matrix (W d m) (W d m) K,
      (∀ σ : Equiv.Perm (Fin m), B * permMat K d σ = permMat K d σ * B) → A * B = B * A) :
    A ∈ Submodule.span K (Set.range (fun σ : Equiv.Perm (Fin m) => permMat K d σ)) := by
  let r : Equiv.Perm (Fin m) →* Matrix (W d m) (W d m) K :=
    { toFun := permMat K d
      map_one' := by
        ext x y
        simp [permMat, Matrix.one_apply]
      map_mul' := by
        intro σ τ
        ext x y
        rw [Matrix.mul_apply]
        simp only [permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl }
  exact matrix_double r A hc

end Mix56
end

section
namespace Mix56

variable {K : Type} [Field K] {d m : ℕ}

private noncomputable def occ (p : W d m × W d m) : (Fin d × Fin d) →₀ ℕ :=
  ∑ i, Finsupp.single (p.1 i, p.2 i) 1

private theorem occ_eq_card (p : W d m × W d m) (a : Fin d × Fin d) :
    occ p a = Fintype.card {i // (p.1 i, p.2 i) = a} := by
  simp [occ, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]

private theorem const_on_occ (A : Matrix (W d m) (W d m) K)
    (hc : ∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A)
    (p q : W d m × W d m) (hpq : occ p = occ q) : A p.1 p.2 = A q.1 q.2 := by
  let x : Fin m → Fin d × Fin d := fun i => (p.1 i, p.2 i)
  let y : Fin m → Fin d × Fin d := fun i => (q.1 i, q.2 i)
  have he (a : Fin d × Fin d) :
      Fintype.card {i // x i = a} = Fintype.card {i // y i = a} := by
    exact (occ_eq_card p a).symm.trans ((congrArg (· a) hpq).trans (occ_eq_card q a))
  let e := fun a => Fintype.equivOfCardEq (he a)
  let σ : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv e
  have hσ (i : Fin m) : y (σ i) = x i := Equiv.ofFiberEquiv_map e i
  have h₁ : q.1 ∘ σ = p.1 := funext fun i => congrArg Prod.fst (hσ i)
  have h₂ : q.2 ∘ σ = p.2 := funext fun i => congrArg Prod.snd (hσ i)
  have hiff (z : W d m) : z ∘ σ = p.2 ↔ z = q.2 := by
    rw [← h₂]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (σ.symm i), by rintro rfl; rfl⟩
  have hh := congrArg (fun M : Matrix (W d m) (W d m) K => M q.1 p.2) (hc σ)
  simpa [Matrix.mul_apply, permMat, hiff, h₁] using hh.symm

private theorem dual_expand (φ : Module.Dual K (Matrix (W d m) (W d m) K))
    (A : Matrix (W d m) (W d m) K) :
    φ A = ∑ p : W d m × W d m, φ (Matrix.single p.1 p.2 1) * A p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

open MvPolynomial in
private theorem schur_core
    (dense : ∀ P : MvPolynomial (Fin d × Fin d) K,
      (∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → eval (fun z => g z.1 z.2) P = 0) → P = 0)
    (A : Matrix (W d m) (W d m) K)
    (hc : ∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A) :
    A ∈ Submodule.span K {B | ∃ g : Matrix (Fin d) (Fin d) K, IsUnit g ∧ B = powMat m g} := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let c := fun p : W d m × W d m => φ (Matrix.single p.1 p.2 1)
  let P : MvPolynomial (Fin d × Fin d) K := ∑ p, monomial (occ p) (c p)
  have hp : P = 0 := by
    apply dense
    intro g hg
    have he := (Submodule.mem_dualAnnihilator φ).mp hφ (powMat m g)
      (Submodule.subset_span ⟨g,hg,rfl⟩)
    rw [dual_expand] at he
    rw [← he]
    unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold occ
    rw [monomial_sum_index, map_mul, eval_C, map_prod]
    apply congrArg (c p * ·)
    change (∏ i, eval (fun z : Fin d × Fin d => g z.1 z.2) (X (p.1 i,p.2 i))) = _
    simp [powMat]
  have hz (a : (Fin d × Fin d) →₀ ℕ) : (∑ p with occ p = a, c p) = 0 := by
    have h := congrArg (fun f : MvPolynomial (Fin d × Fin d) K => f.coeff a) hp
    simpa [P, coeff_sum, coeff_monomial, Finset.sum_filter] using h
  rw [dual_expand, ← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem occ)]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
  calc
    _ = (∑ p with occ p = occ q, c p) * A q.1 q.2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp' => ?_
      rw [const_on_occ A hc p q (Finset.mem_filter.mp hp').2]
    _ = 0 := by rw [hz, zero_mul]

theorem schur {K : Type} [Field K] [CharZero K] {d m : ℕ} (A : Matrix (W d m) (W d m) K)
    (hc : ∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A) :
    A ∈ Submodule.span K {B | ∃ g : Matrix (Fin d) (Fin d) K, IsUnit g ∧ B = powMat m g} :=
  schur_core density A hc

end Mix56
end

section
namespace Mix56

private theorem perm_pow_comm {K : Type} [Field K] {d m : ℕ}
    (g : Matrix (Fin d) (Fin d) K) (σ : Equiv.Perm (Fin m)) :
    permMat K d σ * powMat m g = powMat m g * permMat K d σ := by
  ext x y
  let v : W d m := y ∘ σ.symm
  have hv : v ∘ σ = y := funext fun i => by simp [v]
  have hiff (z : W d m) : z ∘ σ = y ↔ z = v := by
    rw [← hv]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (σ.symm i), by rintro rfl; rfl⟩
  have heq : powMat m g (x ∘ σ) (v ∘ σ) = powMat m g x v :=
    Equiv.prod_comp σ (fun i => g (x i) (v i))
  rw [hv] at heq
  simpa only [Matrix.mul_apply, permMat, Matrix.of_apply, hiff, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using heq

theorem average {K : Type} [Field K] [CharZero K] {d m : ℕ}
    (hs : ∀ A : Matrix (W d m) (W d m) K,
      (∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A) →
      A ∈ Submodule.span K {B | ∃ g : Matrix (Fin d) (Fin d) K, IsUnit g ∧ B = powMat m g}) :
    ∃ P : Matrix (W d m) (W d m) K →ₗ[K] Matrix (W d m) (W d m) K,
      P 1 = 1 ∧
      (∀ (g : Matrix (Fin d) (Fin d) K) B, P (powMat m g * B) = powMat m g * P B) ∧
      (∀ B, P B ∈ Submodule.span K {C | ∃ g : Matrix (Fin d) (Fin d) K,
        IsUnit g ∧ C = powMat m g}) := by
  let G := Equiv.Perm (Fin m)
  let r : G →* Matrix (W d m) (W d m) K :=
    { toFun := permMat K d
      map_one' := by
        ext x y
        simp [permMat, Matrix.one_apply]
      map_mul' := by
        intro σ τ
        ext x y
        rw [Matrix.mul_apply]
        simp only [permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl }
  let Q : Matrix (W d m) (W d m) K →ₗ[K] Matrix (W d m) (W d m) K :=
    { toFun := fun B => ∑ σ : G, r σ * B * r σ⁻¹
      map_add' := by intros; simp only [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc,
        Finset.smul_sum] }
  have hQ (B) : Q B = ∑ σ : G, r σ * B * r σ⁻¹ := rfl
  refine ⟨(Fintype.card G : K)⁻¹ • Q, ?_, ?_, ?_⟩
  · have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [LinearMap.smul_apply, hQ]
    simp only [mul_one, ← map_mul, mul_inv_cancel, map_one, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro g B
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hQ, hQ, mul_smul_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    have h : r σ * powMat m g = powMat m g * r σ := perm_pow_comm g σ
    rw [← mul_assoc, h]
    simp only [mul_assoc]
  · intro B
    apply hs
    intro τ
    change _ * r τ = r τ * _
    rw [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, hQ, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft (τ : G)) (fun σ => r σ * B * r σ⁻¹ * r τ)]
    apply Finset.sum_congr rfl
    intro σ _
    change r (τ * σ) * B * r (τ * σ)⁻¹ * r τ = _
    rw [mul_assoc, ← map_mul, mul_inv_rev, mul_assoc σ⁻¹, inv_mul_cancel, mul_one, map_mul]
    simp only [mul_assoc]

end Mix56
end

section
namespace Mix56

variable {K : Type} [Field K] [CharZero K] {d f v m : ℕ}

theorem sw (A : Matrix (W d m) (W d m) K)
    (hc : ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → A * powMat m g = powMat m g * A) :
    A ∈ Submodule.span K (Set.range (fun σ : Equiv.Perm (Fin m) => permMat K d σ)) := by
  apply double
  intro B hB
  have hspan := schur B hB
  clear hB
  induction hspan using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨g,hg,rfl⟩ := hb
    exact hc g hg
  | zero => rw [zero_mul,mul_zero]
  | add a b _ _ ha hb => rw [mul_add,add_mul,ha,hb]
  | smul t a _ ha => rw [mul_smul_comm,smul_mul_assoc,ha]

omit [CharZero K] in
theorem act_add (g h : Matrix (Fin d) (Fin d) K) (z w : H K d f v) :
    act g h (z+w) = act g h z + act g h w := by
  funext x
  simp only [act, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [CharZero K] in
theorem act_smul (g h : Matrix (Fin d) (Fin d) K) (t : K) (z : H K d f v) :
    act g h (t • z) = t • act g h z := by
  funext x
  simp only [act, Pi.smul_apply, smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem full_orbit (hv : v < f) {z : H K d f v} (hz : z ∈ core K d f v) :
    ∃ L : Matrix (W d (f-v)) (W d (f-v)) K →ₗ[K] H K d f v, L 1 = z ∧
      ∀ (g h : Matrix (Fin d) (Fin d) K), g*h=1 → h*g=1 →
        ∀ B, L (powMat (f-v) g * B) = act g h (L B) := by
  obtain ⟨L,hL⟩ := orbit hv hz
  obtain ⟨P,h1,hP,hmem⟩ := average (K := K) (d := d) (m := f-v) schur
  refine ⟨L.comp P, ?_, ?_⟩
  · have he := hL 1 isUnit_one
    rw [powMat_one,inv_one,act_one] at he
    rw [LinearMap.comp_apply,h1,he]
  intro g h hg hh B
  have hu : IsUnit g := ⟨⟨g,h,hg,hh⟩,rfl⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hP]
  generalize he : P B = C
  have hc := he ▸ hmem B
  clear he
  induction hc using Submodule.span_induction with
  | mem c h =>
    obtain ⟨a,ha,rfl⟩ := h
    rw [← powMat_mul, hL _ (hu.mul ha), hL _ ha, Matrix.mul_inv_rev,
      Matrix.inv_eq_right_inv hg, act_mul]
  | zero => funext x; simp [act]
  | add a b _ _ ha hb => rw [mul_add,map_add,map_add,act_add,ha,hb]
  | smul t a _ ha => rw [mul_smul_comm,map_smul,map_smul,act_smul,ha]

end Mix56
end

section
namespace Mix56
variable {K : Type} [Field K] {d f v : ℕ}

private theorem contract (p : Fin v ↪ Fin f)
    (g h : Matrix (Fin d) (Fin d) K) (gh : g * h = 1)
    (x : W d f × W d v) (hx : neg x) :
    (∑ t : W d v, ∏ j, g (x.1 (p j)) (t j) * h (t j) (x.2 j)) = 0 := by
  have bad : ∃ j, x.1 (p j) ≠ x.2 j := by
    by_contra! he
    obtain ⟨a, ha⟩ := hx
    apply ha.not_ge
    apply Finset.card_le_card_of_injOn p _ p.injective.injOn
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he j).trans (Finset.mem_filter.mp hj).2⟩
  obtain ⟨j, hj⟩ := bad
  rw [← Fintype.prod_sum (fun j t => g (x.1 (p j)) t * h t (x.2 j))]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [← Matrix.mul_apply, gh, Matrix.one_apply, ite_eq_right hj]

private theorem ins_zero (hv : v < f)
    (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (ht : ∀ p a, (a ∈ Set.range (skip p) ↔ a ∉ Set.range p))
    (p : Fin v ↪ Fin f) (z : W d (f-v) → K)
    (g h : Matrix (Fin d) (Fin d) K) (gh : g * h = 1)
    (x : W d f × W d v) (hx : neg x) :
    act g h (ins skip p z) x = 0 := by
  classical
  have hcover (a : Fin f) : a ∈ Set.range (skip p) ∨ a ∈ Set.range p := by
    rw [ht]
    exact or_iff_not_imp_left.mpr not_not.mp
  let e : (Fin (f-v) ⊕ Fin v) ≃ Fin f :=
    Equiv.ofBijective (Sum.elim (skip p) p) (by
      apply (Fintype.bijective_iff_surjective_and_card _).mpr
      constructor
      · intro a
        rcases hcover a with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr i, rfl⟩
      · simp [Nat.sub_add_cancel hv.le])
  let E : W d f ≃ W d (f-v) × W d v :=
    Equiv.ofBijective (fun y => (y ∘ skip p, y ∘ p)) (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro y y' hy
        funext a
        rcases hcover a with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact congrFun (congrArg Prod.fst hy) i
        · exact congrFun (congrArg Prod.snd hy) i
      · simp [W, ← pow_add, Nat.sub_add_cancel hv.le])
  let L (a : W d (f-v)) := z a * ∏ j, g (x.1 (skip p j)) (a j)
  let R (b : W d v) := ∏ j, g (x.1 (p j)) (b j) * h (b j) (x.2 j)
  let Y (y : W d (f-v) × W d v) := L y.1 * R y.2
  unfold act
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ y : W d f, Y (E y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (y ∘ p)]
      · have hp : ins skip p z (y,y ∘ p) = z (y ∘ skip p) := by simp [ins, Function.comp_def]
        have hprod : (∏ i, g (x.1 i) (y i)) = (∏ j, g (x.1 (skip p j)) (y (skip p j))) *
            (∏ j, g (x.1 (p j)) (y (p j))) := by
          rw [← e.prod_comp (fun i => g (x.1 i) (y i)), Fintype.prod_sum_type]
          rfl
        rw [hp, hprod]
        change _ = L (y ∘ skip p) * R (y ∘ p)
        simp only [L, R, Function.comp_apply, Finset.prod_mul_distrib, mul_assoc]
      · intro b _ hne
        have hbad : ¬ ∀ j, y (p j) = b j := fun hh => hne (funext hh).symm
        simp [ins, hbad]
      · simp
    _ = 0 := by
      rw [E.sum_comp Y, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro a _
      change ∑ b, L a * R b = 0
      rw [← Finset.mul_sum, show ∑ b, R b = 0 from contract p g h gh x hx, mul_zero]

theorem forward {K : Type} [Field K] {d f v : ℕ} (hv : v < f)
    (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (_hs : ∀ p, StrictMono (skip p))
    (ht : ∀ p a, (a ∈ Set.range (skip p) ↔ a ∉ Set.range p)) :
    Set.range (combine (K := K) (d := d) skip) ⊆ core K d f v := by
  rintro _ ⟨z,rfl⟩ g h gh _ x hx
  simp only [act, combine, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun p _ => ins_zero hv skip ht p (z p) g h gh x hx

end Mix56
end

section
namespace Mix56

variable {K : Type} [Field K] {d f v q : ℕ}

private noncomputable def wd (d : ℕ) (e : Fin q ⊕ Fin v ≃ Fin f) :
    W d f ≃ W d q × W d v :=
  (e.symm.arrowCongr (Equiv.refl (Fin d))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private noncomputable def slotPair (e : Fin q ⊕ Fin v ≃ Fin f) (x : W d q → K) :
    Matrix (W d f) (W d f) K →ₗ[K] H K d f v where
  toFun A y := ∑ b, A y.1 ((wd d e).symm (b, y.2)) * x b
  map_add' A B := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c A := by ext; simp [mul_assoc, Finset.mul_sum]

private theorem expand_single (x : W d q → K)
    (L : (W d q → K) →ₗ[K] H K d f v) (a : W d f) (c : W d v) :
    L x (a,c) = ∑ b, L (Pi.single b 1) (a,c) * x b := by
  have hx : x = ∑ b, x b • (Pi.single b 1 : W d q → K) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [hx, map_sum]
  simp [Finset.sum_apply, mul_comm]

private theorem pow_split (e : Fin q ⊕ Fin v ≃ Fin f)
    (g : Matrix (Fin d) (Fin d) K) (u w : W d f) :
    powMat f g u w = powMat q g (wd d e u).1 (wd d e w).1 *
      powMat v g (wd d e u).2 (wd d e w).2 := by
  simp only [powMat, Matrix.of_apply]
  rw [← e.prod_comp (fun i => g (u i) (w i)), Fintype.prod_sum_type]
  rfl

private theorem perm_slotPair
    (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (ht : ∀ p a, (a ∈ Set.range (skip p) ↔ a ∉ Set.range p))
    (e : Fin (f-v) ⊕ Fin v ≃ Fin f) (σ : Equiv.Perm (Fin f))
    (x : W d (f-v) → K) :
    slotPair e x (permMat K d σ) ∈ Set.range (combine skip) := by
  let p : Fin v ↪ Fin f := ⟨fun i => σ (e (.inr i)),
    σ.injective.comp (e.injective.comp Sum.inr_injective)⟩
  have hτ (i : Fin (f-v)) : σ (e (.inl i)) ∈ Set.range (skip p) := by
    apply (ht p _).mpr
    rintro ⟨j,hj⟩
    cases e.injective (σ.injective (show σ (e (.inr j)) = σ (e (.inl i)) from hj))
  choose τ hτ using hτ
  classical
  refine ⟨fun r => if r = p then (fun w => x (w ∘ τ)) else 0, ?_⟩
  funext y
  rw [combine, Finset.sum_apply, Finset.sum_eq_single p]
  · have he : (wd d e (y.1 ∘ σ)).1 = (y.1 ∘ skip p) ∘ τ := by
      funext i
      change y.1 (σ (e (.inl i))) = y.1 (skip p (τ i))
      rw [hτ]
    have hc : (wd d e (y.1 ∘ σ)).2 = y.2 ↔ ∀ j, y.1 (p j) = y.2 j := funext_iff
    simp only [ins, slotPair, LinearMap.coe_mk, AddHom.coe_mk, permMat,
      Matrix.of_apply, Equiv.eq_symm_apply, Prod.ext_iff, he, hc]
    by_cases h : ∀ j, y.1 (p j) = y.2 j <;> simp [h, ite_mul]
  · intro r _ hr
    simp [hr, ins]
  · simp



private noncomputable def assemble (e : Fin q ⊕ Fin v ≃ Fin f)
    (L : (W d q → K) →ₗ[K] H K d f v) : Matrix (W d f) (W d f) K :=
  Matrix.of fun a w => L (Pi.single (wd d e w).1 1) (a, (wd d e w).2)

private theorem assembled_comm (e : Fin q ⊕ Fin v ≃ Fin f)
    (L : (W d q → K) →ₗ[K] H K d f v)
    (hL : ∀ (g h : Matrix (Fin d) (Fin d) K), g*h=1 → h*g=1 →
      ∀ x, L ((powMat q g).mulVec x) = act g h (L x))
    (g : Matrix (Fin d) (Fin d) K) (hg : IsUnit g) :
    assemble e L * powMat f g = powMat f g * assemble e L := by
  obtain ⟨u,rfl⟩ := hg
  ext a w
  let t := (wd d e w).1
  let c := (wd d e w).2
  have h := congrArg (fun z : H K d f v => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (flat z) (powMat v (↑u)))
    (hL (↑u) (↑u⁻¹) u.mul_inv u.inv_mul (Pi.single t 1))

  rw [flat_act, Matrix.mul_assoc _ (powMat v (↑u⁻¹ : Matrix (Fin d) (Fin d) K)) (powMat v (↑u : Matrix (Fin d) (Fin d) K)), ← powMat_mul, u.inv_mul, powMat_one,
    Matrix.mul_one] at h
  refine Eq.trans ?_ (congrArg (fun B => B a c) h)
  rw [Matrix.mul_apply, ← (wd d e).symm.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [flat, assemble, Matrix.of_apply, pow_split e, Equiv.apply_symm_apply,
    expand_single ((powMat q (↑u)).col t) L, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, t, c]




theorem inter {K : Type} [Field K] [CharZero K] {d f v : ℕ} (hv : v < f)
    (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (_hs : ∀ p, StrictMono (skip p))
    (ht : ∀ p a, (a ∈ Set.range (skip p) ↔ a ∉ Set.range p))
    (hsw : ∀ A : Matrix (W d f) (W d f) K,
      (∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → A * powMat f g = powMat f g * A) →
      A ∈ Submodule.span K (Set.range (fun σ : Equiv.Perm (Fin f) => permMat K d σ)))
    (L : (W d (f-v) → K) →ₗ[K] H K d f v)
    (hL : ∀ (g h : Matrix (Fin d) (Fin d) K), g*h=1 → h*g=1 →
      ∀ x, L ((powMat (f-v) g).mulVec x) = act g h (L x))
    (x : W d (f-v) → K) : L x ∈ Set.range (combine skip) := by
  -- The range hypothesis already gives all needed lifts of the free coordinates.

  let e : Fin (f-v) ⊕ Fin v ≃ Fin f :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hv.le))
  have he : L x = slotPair e x (assemble e L) := by
    funext y
    simp only [slotPair, LinearMap.coe_mk, AddHom.coe_mk, assemble, Matrix.of_apply,
      Equiv.apply_symm_apply]
    exact expand_single x L y.1 y.2
  rw [he]
  have hsub : Submodule.span K (Set.range (fun σ : Equiv.Perm (Fin f) => permMat K d σ)) ≤
      (LinearMap.range (combineL K d skip)).comap (slotPair e x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,rfl⟩
    exact perm_slotPair skip ht e σ x
  exact hsub (hsw _ (assembled_comm e L hL))

end Mix56
end

section
namespace Mix56

noncomputable def put {K I : Type} [Field K] [DecidableEq I] (j : I) :
    (I → K) →ₗ[K] Matrix I I K where
  toFun x := Matrix.of fun a b => if b = j then x a else 0
  map_add' x y := by
    ext a b
    by_cases h : b = j <;> simp [h]
  map_smul' c x := by
    ext a b
    simp [mul_ite]

theorem put_mul {K I : Type} [Field K] [DecidableEq I] [Fintype I] (j : I)
    (A : Matrix I I K) (x : I → K) :
    put j (A.mulVec x) = A * put j x := by
  ext a b
  by_cases h : b = j <;> simp [put,h,Matrix.mul_apply,Matrix.mulVec,dotProduct]

theorem core_eq {K : Type} [Field K] [CharZero K] {d f v : ℕ} (hv : v < f)
    (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (hs : ∀ p, StrictMono (skip p))
    (ht : ∀ p a, (a ∈ Set.range (skip p) ↔ a ∉ Set.range p)) :
    Set.range (combine (K := K) (d := d) skip) = core K d f v := by
  refine Set.Subset.antisymm (forward hv skip hs ht) ?_
  intro z hz
  obtain ⟨L,h1,hL⟩ := full_orbit hv hz
  let R := LinearMap.range (combineL K d skip)
  have he (j : W d (f-v)) : L (Matrix.single j j 1) ∈ R := by
    have H : put j (Pi.single j (1 : K)) = Matrix.single j j 1 := by
      ext a b
      by_cases ha : a = j <;> by_cases hb : b = j <;>
        simp [put,Pi.single_apply,Matrix.single_apply,ha,hb] <;> grind
    rw [← H]
    refine inter hv skip hs ht sw (L.comp (put j)) ?_ (Pi.single j 1)
    intro g h hg hh x
    rw [LinearMap.comp_apply,put_mul,hL g h hg hh]
    rfl
  have hz' : ∑ j : W d (f-v), L (Matrix.single j j 1) ∈ R := R.sum_mem (fun j _ ↦ he j)
  rw [← map_sum, Matrix.sum_single_one, h1] at hz'
  exact hz'

end Mix56
end

section
namespace Mix56

theorem ranks {K : Type} [Field K] {d f v : ℕ} (t : ℕ)
    (skip : (Fin v ↪ Fin f) → (Fin (f-v) → Fin f))
    (hcore : Set.range (combine (K := K) (d := d) skip) = core K d f v) :
    let P := Fin v ↪ Fin f
    let D := W d (f-v) → K
    ∀ (S : Type) [Fintype S] (n a b : S → ℕ),
      let source := ∀ s, Fin (n s) → Fin (a s) → K
      let target := ∀ s, Fin (n s) → Fin (b s) → K
      ∀ (split : D ≃ₗ[K] source) (π : H K d f v →ₗ[K] target)
        (A : ∀ s, Matrix (Fin (b s)) (P × Fin (a s)) K),
        (∀ (z : D) (p : P) (s : S) (i : Fin (n s)) (j : Fin (b s)),
          π (ins skip p z) s i j = ∑ l, A s j (p,l) * split z s i l) →
        let mapAll := fun (z : Fin t → P → D) (u : Fin t) =>
          π (combine skip (z u))
        (∀ z, (mapAll z = 0 ↔
          ∀ u s i j, (∑ p, ∑ l, A s j (p,l) * split (z u p) s i l) = 0)) ∧
        (∀ y : Fin t → target,
          (y ∈ Set.range mapAll ↔ ∀ u, y u ∈ π '' core K d f v)) ∧
        Module.finrank K ↥(Submodule.span K (Set.range mapAll)) =
          t * ∑ s : S, n s * (A s).rank := by
  classical
  intro P D S _ n a b source target split π A hπ mapAll
  have hval (z : Fin t → P → D) (u : Fin t) (s : S) (i : Fin (n s)) (j : Fin (b s)) :
      mapAll z u s i j = ∑ p, ∑ l, A s j (p,l) * split (z u p) s i l := by
    let ev : target →ₗ[K] K :=
      { toFun := fun y => y s i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev (π (∑ p, ins skip p (z u p))) = _
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl (fun p _ => hπ _ p s i j)
  refine ⟨?_, ?_, ?_⟩
  · intro z
    constructor
    · intro hz u s i j
      rw [← hval, hz]
      rfl
    · intro h
      funext u s i j
      exact (hval z u s i j).trans (h u s i j)
  · intro y
    rw [← hcore]
    constructor
    · rintro ⟨z,rfl⟩ u
      exact ⟨combine skip (z u), ⟨z u,rfl⟩,rfl⟩
    · intro hy
      have hex (u : Fin t) : ∃ w : P → D, π (combine skip w) = y u := by
        obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hy u
        exact ⟨w, hw⟩
      choose z hz using hex
      exact ⟨z, funext hz⟩
  · let E := ∀ _ : Fin t, ∀ s : S, Fin (n s) → ↥(LinearMap.range (A s).mulVecLin)
    let ι : E →ₗ[K] (Fin t → target) :=
      { toFun := fun z u s i => (z u s i).val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hι : Function.Injective ι := by
      intro x y h
      funext u s i
      exact Subtype.ext (congrFun (congrFun (congrFun h u) s) i)
    have hmul (z : Fin t → P → D) (u : Fin t) (s : S) (i : Fin (n s)) :
        (A s).mulVecLin (fun p => split (z u p.1) s i p.2) = mapAll z u s i := by
      funext j
      rw [hval]
      exact Fintype.sum_prod_type (fun p => A s j p * split (z u p.1) s i p.2)
    have heq : Set.range mapAll = (LinearMap.range ι : Set (Fin t → target)) := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨fun u s i => ⟨mapAll z u s i, ⟨_, hmul z u s i⟩⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        choose w hw using fun u s i => (x u s i).property
        let z : Fin t → P → D := fun u p =>
          split.symm (fun s i l => w u s i (p,l))
        refine ⟨z, ?_⟩
        funext u s i
        rw [← hmul]
        simp only [z, LinearEquiv.apply_symm_apply]
        exact hw u s i
    rw [heq, Submodule.span_eq, LinearMap.finrank_range_of_inj hι]
    simp only [E, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Matrix.rank]

end Mix56
end

theorem Conjectures.LanglandsBridges.MixedTransferCommonKernelImage : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (d f v t : ℕ), 0 < d → 0 < v → v < f →
      let q := f - v
      let P := Fin v ↪ Fin f
      let J := Fin d
      let D := (Fin q → J) → K
      let T := (Fin f → J) × (Fin v → J)
      let H := T → K
      ∀ skip : P → (Fin q → Fin f),
        (∀ p, StrictMono (skip p)) →
        (∀ p a, (a ∈ Set.range (skip p) ↔ a ∉ Set.range p)) →
        let ins := fun (p : P) (z : D) (x : T) =>
          if (∀ j, x.1 (p j) = x.2 j) then z (x.1 ∘ skip p) else 0
        let act := fun (g h : Matrix J J K) (z : H) (x : T) =>
          ∑ y : T, z y * (∏ i, g (x.1 i) (y.1 i)) * (∏ i, h (y.2 i) (x.2 i))
        let neg := fun (x : T) => ∃ j : J,
          (Finset.univ.filter (fun i => x.1 i = j)).card <
            (Finset.univ.filter (fun i => x.2 i = j)).card
        let core := {z : H | ∀ g h : Matrix J J K, g * h = 1 → h * g = 1 →
          ∀ x : T, (neg x → act g h z x = 0)}
        let combine := fun (z : P → D) => ∑ p, ins p (z p)
        Set.range combine = core ∧
        ∀ (S : Type) [Fintype S] (n a b : S → ℕ),
          let source := ∀ s, Fin (n s) → Fin (a s) → K
          let target := ∀ s, Fin (n s) → Fin (b s) → K
          ∀ (split : D ≃ₗ[K] source) (π : H →ₗ[K] target)
            (A : ∀ s, Matrix (Fin (b s)) (P × Fin (a s)) K),
            (∀ (z : D) (p : P) (s : S) (i : Fin (n s)) (j : Fin (b s)),
              π (ins p z) s i j = ∑ l, A s j (p,l) * split z s i l) →
            let mapAll := fun (z : Fin t → P → D) (u : Fin t) =>
              π (combine (z u))
            (∀ z, (mapAll z = 0 ↔
              ∀ u s i j, (∑ p, ∑ l, A s j (p,l) * split (z u p) s i l) = 0)) ∧
            (∀ y : Fin t → target,
              (y ∈ Set.range mapAll ↔ ∀ u, y u ∈ π '' core)) ∧
            Module.finrank K ↥(Submodule.span K (Set.range mapAll)) =
              t * ∑ s : S, n s * (A s).rank) := by
  classical
  intro K _ _ _ d f v t _ _ hv q P J D T H skip hs ht ins act neg core combine
  have he := Mix56.core_eq (K := K) (d := d) hv skip hs ht
  exact ⟨he, Mix56.ranks t skip he⟩
