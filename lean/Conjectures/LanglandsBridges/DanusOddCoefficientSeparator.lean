import Mathlib

theorem Conjectures.LanglandsBridges.DanusOddCoefficientSeparator : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] (S : Set (I → k)),
      let J := fun T : Set (I → k) => ⨅ x ∈ T, RingHom.ker (MvPolynomial.eval x)
      J S ⊔ J ((fun x => -x) '' S) = ⊤ →
      ∃ p : MvPolynomial I k, (∀ x ∈ S, MvPolynomial.eval x p = 1) ∧
        ∀ d ∈ p.support, Odd (d.sum fun _ n => n)) := by
  classical
  intro k I _ _ S J h
  have h1 : (1 : MvPolynomial I k) ∈ J S ⊔ J ((fun x => -x) '' S) := by
    rw [h]
    trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  simp only [J, Ideal.mem_iInf, RingHom.mem_ker] at ha hb
  refine ⟨∑ d ∈ b.support, MvPolynomial.monomial d
    (b.coeff d - b.coeff d * (-1 : k) ^ (d.sum fun _ n => n)), ?_, ?_⟩
  · intro x hx
    have hbx : MvPolynomial.eval x b = 1 := by
      simpa only [map_add, ha x hx, zero_add, map_one] using
        congrArg (MvPolynomial.eval x) hab
    have hneg : MvPolynomial.eval (-x) b = 0 := hb (-x) ⟨x, hx, rfl⟩
    trans MvPolynomial.eval x b - MvPolynomial.eval (-x) b
    · rw [map_sum, MvPolynomial.eval_eq x b, MvPolynomial.eval_eq (-x) b,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      have hsign : (∏ i ∈ d.support, (-x) i ^ d i) =
          (-1 : k) ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, x i ^ d i := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => neg_pow (x i) (d i)
      rw [MvPolynomial.eval_monomial, hsign, sub_mul, mul_assoc]
      rfl
    · rw [hbx, hneg, sub_zero]
  · intro d hd
    by_contra he
    apply MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [MvPolynomial.coeff_monomial]
    split
    · subst e
      rw [(Nat.not_odd_iff_even.mp he).neg_one_pow, mul_one, sub_self]
    · rfl
