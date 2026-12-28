import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilChart

private theorem distinguish {K : Type} [Field K] [Infinite K] (a b : ℤ)
    (h : ∀ u : Kˣ, (u : K)^a = (u : K)^b) : a = b := by
  let c : ℤ := 1 - min a b
  have ha : 0 < a + c := by unfold c; omega
  have hb : 0 < b + c := by unfold c; omega
  have he : (Polynomial.X : Polynomial K) ^ (a+c).toNat =
      Polynomial.X ^ (b+c).toNat := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega), zero_pow (by omega)]
    have hh : x^a = x^b := h (Units.mk0 x hx)
    rw [← zpow_natCast, ← zpow_natCast x (b+c).toNat,
      Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le,
      zpow_add₀ hx, zpow_add₀ hx, hh]
  have hh := congrArg Polynomial.natDegree he
  simp only [Polynomial.natDegree_X_pow] at hh
  omega

open MvPolynomial in
private theorem diag {K : Type} [Field K] [Infinite K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (w : Fin n → K) (v : K)
    (h : ∀ x : Fin n → K, eval (fun i => w i * x i) P = v * eval x P)
    (q : Fin n →₀ ℕ) (hq : P.coeff q ≠ 0) : ∏ i, w i ^ q i = v := by
  have he : (∑ r ∈ P.support, monomial r ((∏ i, w i ^ r i) * P.coeff r)) = C v * P := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, eval_C, ← h, eval_eq' (fun i => w i * x i), map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp_rw [mul_pow, prod_mul_distrib]
    ring
  have e := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff q) he
  have hmem : q ∈ P.support := mem_support_iff.mpr hq
  apply mul_right_cancel₀ hq
  simpa [coeff_sum, coeff_monomial, coeff_C_mul, hmem] using e

theorem weights {K:Type} [Field K] [Infinite K] {n d:ℕ}
    (P:MvPolynomial (Fin n) K) (β:Fin n → Fin d → ℤ) (α:Fin d → ℤ)
    (h:∀ (t:Fin d → Kˣ) (x:Fin n → K),
      MvPolynomial.eval (fun i => (∏ z,(t z:K)^(β i z))*x i) P =
        (∏ z,(t z:K)^(α z))*MvPolynomial.eval x P) :
    ∀ q, P.coeff q ≠ 0 → ∀ z, ∑ i,(q i:ℤ)*β i z=α z := by
  intro q hq z
  apply distinguish (K := K)
  intro u
  let t : Fin d → Kˣ := fun j => if j = z then u else 1
  have ht (w : Fin d → ℤ) : ∏ j, (t j : K) ^ w j = (u : K) ^ w z := by
    rw [prod_eq_single z]
    · simp [t]
    · intro j _ hj
      simp [t, hj]
    · simp
  have e := diag P (fun i => ∏ j, (t j : K) ^ β i j)
    (∏ j, (t j : K) ^ α j) (h t) q hq
  simp_rw [ht] at e
  rw [← e]
  suffices aux : ∀ s : Finset (Fin n), (u : K) ^ (∑ i ∈ s, (q i : ℤ) * β i z) =
      ∏ i ∈ s, ((u : K) ^ β i z) ^ q i from aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, zpow_add₀ u.ne_zero, ih, zpow_mul', zpow_natCast]

end NilChart
