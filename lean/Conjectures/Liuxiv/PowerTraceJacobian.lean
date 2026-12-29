import Mathlib

open MvPolynomial

lemma ptjChain {K I : Type} [Field K] [Fintype I]
    (f : I → MvPolynomial I K) (i : I) (p : MvPolynomial I K) :
    pderiv i (aeval f p) = ∑ j, aeval f (pderiv j p) * pderiv i (f j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p a hp =>
    simp only [map_mul,aeval_X,pderiv_mul,map_add,add_mul,Finset.sum_add_distrib,
      hp,Finset.sum_mul]
    simp [Pi.single_apply,mul_right_comm]

lemma ptjIndep {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (f : I → MvPolynomial I K)
    (hJ : (Matrix.of fun j i => pderiv i (f j)).det ≠ 0) :
    AlgebraicIndependent K f := by
  have deriv (p : MvPolynomial I K) (hp : aeval f p = 0) (j : I) :
      aeval f (pderiv j p) = 0 := by
    have he : Matrix.vecMul (fun j => aeval f (pderiv j p))
        (Matrix.of fun j i => pderiv i (f j)) = 0 := by
      funext i
      exact (ptjChain f i p).symm.trans (by rw [hp,map_zero];rfl)
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hJ he) j
  have step (N : ℕ) : ∀ p : MvPolynomial I K, p.totalDegree ≤ N →
      aeval f p = 0 → p = 0 := by
    induction N with
    | zero =>
      intro p hn hp
      have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
      rw [he,aeval_C] at hp
      exact he.trans hp
    | succ N ih =>
      intro p hn hp
      have hdz (i : I) : pderiv i p = 0 := by
        refine ih _ ?_ (deriv p hp i)
        apply Finset.sup_le
        intro m hm
        rw [mem_support_iff,coeff_pderiv] at hm
        have h := (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))).trans hn
        rw [Finsupp.sum_fintype _ _ (by simp)] at h ⊢
        simp only [Finsupp.add_apply,Finset.sum_add_distrib,Finsupp.single_apply,
          Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
        omega
      have he : p = C (p.coeff 0) := by
        ext m
        rw [coeff_C]
        split_ifs with hm
        · subst m; rfl
        obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
        have hi' := Finsupp.mem_support_iff.mp hi
        let m' := m - Finsupp.single i 1
        have h := coeff_pderiv (i := i) p m'
        have ha : m' + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
        rw [hdz,ha] at h
        change (0 : K) = p.coeff m * ((m' i : K) + 1) at h
        exact (mul_eq_zero.mp h.symm).resolve_right (by
          exact_mod_cast Nat.succ_ne_zero (m' i))
      rw [he,aeval_C] at hp
      exact he.trans hp
  exact algebraicIndependent_iff.mpr fun p hp => step _ p le_rfl hp


theorem Conjectures.Liuxiv.PowerTraceJacobian : (∀ (K : Type) [Field K] [CharZero K] (r n s : ℕ),
  let I := Fin r
  let V := Fin n
  let P := MvPolynomial I K
  ∀ (w : V → I → ℤ) (d : I → ℕ) (x : I → K),
    let μ := fun a : V => ∑ i, (MvPolynomial.C (w a i : K) : P) * (MvPolynomial.X i : P)
    let J : Matrix I I K := Matrix.of fun j i =>
      (d j : K) * ∑ a : V with w a ≠ 0,
        (w a i : K) * (∑ u, (w a u : K) * x u) ^ (d j - 1)
    (∀ j, 0 < d j) → J.det ≠ 0 →
    ∀ (M : Matrix V V (MvPolynomial (Fin s) K)) (φ : Fin s → P),
      let T := M.map (MvPolynomial.aeval φ)
      (∀ i j, j < i → T i j = 0) → (∀ a, T a a = μ a) →
      AlgebraicIndependent K (fun j => Matrix.trace (M ^ d j))) := by
  classical
  intro K _ _ r n s I V P w d x μ J hd hj M φ T ht hm
  have htri : T.BlockTriangular id := fun i j hij => ht i j hij
  have hdiag (a : V) (k : ℕ) : (T ^ k) a a = (μ a)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply,Finset.sum_eq_single a,ih,hm,pow_succ]
      · intro b _ hba
        rcases lt_or_gt_of_ne hba with h|h
        · rw [htri.pow k (i := a) (j := b) h,zero_mul]
        · rw [ht b a h,mul_zero]
      · simp
  let f := fun j : I => ∑ a, μ a ^ d j
  apply AlgebraicIndependent.of_comp (MvPolynomial.aeval φ)
  have hf : (MvPolynomial.aeval φ) ∘ (fun j => Matrix.trace (M ^ d j)) = f := by
    funext j
    rw [Function.comp_apply,AddMonoidHom.map_trace]
    change Matrix.trace ((M ^ d j).map (MvPolynomial.aeval φ).toRingHom) = _
    rw [Matrix.map_pow]
    change Matrix.trace (T ^ d j) = f j
    simp only [Matrix.trace,Matrix.diag_apply,hdiag,f]
  rw [hf]
  apply ptjIndep
  let D := Matrix.of fun j i => pderiv i (f j)
  have hμ (a : V) (i : I) : pderiv i (μ a) = C (w a i : K) := by
    unfold μ
    rw [map_sum,Finset.sum_eq_single i]
    · rw [pderiv_C_mul,pderiv_X_self,mul_one]
    · intro j _ h
      rw [pderiv_C_mul,pderiv_X_of_ne h,mul_zero]
    · simp
  have hDJ : D.map (eval x) = J := by
    ext j i
    simp only [D, Matrix.map_apply, Matrix.of_apply, f, J, map_sum,pderiv_pow,hμ,
      map_mul,map_natCast,map_pow,eval_C]
    rw [Finset.sum_filter_of_ne,Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro a _
      simp only [μ,map_sum,map_mul,eval_C,eval_X]
      ring
    · intro a _ h h0
      exact h (by simp [h0])
  intro h
  apply hj
  rw [← hDJ]
  change ((eval x).mapMatrix D).det = 0
  rw [← RingHom.map_det]
  change D.det = 0 at h
  rw [h,map_zero]
