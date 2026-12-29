import Mathlib

theorem Conjectures.LanglandsBridges.IntrinsicOutsideSectionAffineLift : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      (m n d : ℕ),
      let V := Fin m → k
      let W := Fin n → k
      let Y := Fin d → k
      let I := Option (Fin m)
      let J := Fin n ⊕ Fin d
      let input := fun (b : k) (v : V) => fun i : I =>
        match i with
        | none => b
        | some j => v j
      ∀ (P : J → MvPolynomial I k)
        (arc : Fin 4 → k) (lift : (W × Y) →ₗ[k] V),
        let F := fun (x : I → k) (j : J) => MvPolynomial.eval x (P j)
        let D := fun (x : I → k) (j : J) =>
          ∑ i, MvPolynomial.eval (0 : I → k) (MvPolynomial.pderiv i (P j)) * x i
        arc ≠ 0 → arc 2 = 0 → arc 0 + arc 1 = 0 →
        arc 1 + arc 2 + arc 3 = 0 → arc 0 + arc 3 = 0 →
        (∀ (t : k) (x : I → k), (t ≠ 0 → F (t^3 • x) = t^3 • F x)) →
        (∀ (w : W) (y : Y), D (input 0 (lift (w,y))) =
          Sum.elim w (arc 0 • y)) →
        arc 0 ≠ 0 ∧
        (∀ x, F x = D x) ∧
        (∀ a : J → k, ∃ v : V, F (input 0 v) = a) ∧
        ∃ r : V, ∀ v : V, ∀ b : k,
          F (input b (v + b • r)) = F (input 0 v)) := by
  classical
  intro k instK instChar instAC m n d V W Y I J input P arc lift F D
  intro harc h2 h01 _h123 h03 hscale hlift
  have ha0 : arc 0 ≠ 0 := by
    intro hz
    have h1 : arc 1 = 0 := by
      simpa only [hz, zero_add] using h01
    have h3 : arc 3 = 0 := by
      simpa only [hz, zero_add] using h03
    apply harc
    funext i
    fin_cases i
    · exact hz
    · exact h1
    · exact h2
    · exact h3
  haveI : Infinite k := by
    first
    | infer_instance
    | apply IsAlgClosed.infinite
  have horigin (p q : Polynomial k)
      (h : ∀ t : k, t ≠ 0 →
        Polynomial.eval t p = Polynomial.eval t q) :
      Polynomial.eval (0 : k) p = Polynomial.eval (0 : k) q := by
    have he : (Polynomial.X : Polynomial k) * p = Polynomial.X * q := by
      apply Polynomial.funext
      intro t
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      by_cases ht : t = 0
      · simp [ht]
      · rw [h t ht]
    have hpq : p = q := mul_left_cancel₀ Polynomial.X_ne_zero he
    rw [hpq]
  have hFD : ∀ x, F x = D x := by
    intro x
    let B : MvPolynomial I k → k := fun p =>
      ∑ i, MvPolynomial.eval (0 : I → k) (MvPolynomial.pderiv i p) * x i
    have hexpand (p : MvPolynomial I k) :
        ∃ q : Polynomial k, ∀ t : k,
          MvPolynomial.eval (t ^ 3 • x) p =
            MvPolynomial.eval (0 : I → k) p +
              t ^ 3 * (B p + t ^ 3 * Polynomial.eval t q) := by
      induction p using MvPolynomial.induction_on with
      | C a =>
        refine ⟨0, ?_⟩
        intro t
        simp [B, MvPolynomial.pderiv_C]
      | add p r hp hr =>
        obtain ⟨q, hq⟩ := hp
        obtain ⟨s, hs⟩ := hr
        have hb : B (p + r) = B p + B r := by
          simp only [B, map_add, add_mul, Finset.sum_add_distrib]
        refine ⟨q + s, ?_⟩
        intro t
        simp only [map_add, hq t, hs t, hb, Polynomial.eval_add]
        ring
      | mul_X p i hp =>
        obtain ⟨q, hq⟩ := hp
        have hb : B (p * MvPolynomial.X i) =
            MvPolynomial.eval (0 : I → k) p * x i := by
          dsimp only [B]
          rw [Finset.sum_eq_single i]
          · simp [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X]
          · intro j _ hji
            simp [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
              hji, Ne.symm hji]
          · simp
        refine ⟨(Polynomial.C (B p) + Polynomial.X ^ 3 * q) *
          Polynomial.C (x i), ?_⟩
        intro t
        simp only [map_mul, MvPolynomial.eval_X, hq t, hb,
          Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        ring
    funext j
    obtain ⟨q, hq⟩ := hexpand (P j)
    let c := MvPolynomial.eval (0 : I → k) (P j)
    let Q := Polynomial.C (D x j) + Polynomial.X ^ 3 * q
    have hval (t : k) (ht : t ≠ 0) :
        c + t ^ 3 * (D x j + t ^ 3 * Polynomial.eval t q) =
          t ^ 3 * F x j := by
      calc
        _ = F (t ^ 3 • x) j := (hq t).symm
        _ = t ^ 3 * F x j := congrFun (hscale t x ht) j
    have hc : c = 0 := by
      have e := horigin
        (Polynomial.C c + Polynomial.X ^ 3 * Q)
        (Polynomial.X ^ 3 * Polynomial.C (F x j)) (by
          intro t ht
          simp only [Q, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          exact hval t ht)
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using e
    have e := horigin Q (Polynomial.C (F x j)) (by
      intro t ht
      have hv := hval t ht
      rw [hc, zero_add] at hv
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_left_cancel₀ (pow_ne_zero 3 ht) hv)
    simpa [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using e.symm
  have hsurj (a : J → k) : ∃ v : V, D (input 0 v) = a := by
    let w : W := fun i => a (Sum.inl i)
    let y : Y := fun i => (arc 0)⁻¹ * a (Sum.inr i)
    refine ⟨lift (w, y), ?_⟩
    rw [hlift w y]
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      change arc 0 * ((arc 0)⁻¹ * a (Sum.inr i)) = a (Sum.inr i)
      rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  refine ⟨ha0, hFD, ?_, ?_⟩
  · intro a
    obtain ⟨v, hv⟩ := hsurj a
    exact ⟨v, (hFD (input 0 v)).trans hv⟩
  · have hadd (x z : I → k) : D (x + z) = D x + D z := by
      funext j
      simp only [D, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hsmul (a : k) (x : I → k) : D (a • x) = a • D x := by
      funext j
      simp only [D, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_left_comm _ _ _
    obtain ⟨r, hr⟩ := hsurj (-(D (input 1 0)))
    refine ⟨r, ?_⟩
    intro v b
    have hin : input b (v + b • r) =
        input 0 v + b • (input 0 r + input 1 0) := by
      funext i
      cases i <;> simp [input, smul_eq_mul, V, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] <;> ring
    simp only [hFD]
    rw [hin, hadd, hsmul, hadd, hr]
    simp


