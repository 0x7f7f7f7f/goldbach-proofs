import Mathlib

open scoped Polynomial
namespace FFChart

theorem constants {k F : Type} [Field k] [Finite k] [Field F] [Algebra (Polynomial k) F]
    (w : ValuationSubring F) (c : k) :
    algebraMap (Polynomial k) F (Polynomial.C c) ∈ w := by
  let := Fintype.ofFinite k
  by_cases hc : c = 0
  · simp [hc]
  have h := FiniteField.pow_card_sub_one_eq_one c hc
  have hn : Fintype.card k - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  rw [← w.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le hn]
  rw [← map_pow, ← map_pow, ← map_pow, h, map_one, map_one, map_one]

private theorem cancel_pow {F : Type} [Field F] {x : F} (hx : x ≠ 0)
    {i n : ℕ} (hi : i ≤ n) : x⁻¹ ^ n * x ^ i = x⁻¹ ^ (n - i) := by
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hi, pow_add]
  rw [mul_assoc, inv_pow x i, inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]

private theorem control {R F : Type} [CommRing R] [Field F] [Algebra R F]
    (w : ValuationSubring F) (t b : F) (ht : t ∈ w)
    (p : Polynomial R) (hp : p.Monic) (he : p.eval₂ (algebraMap R F) b = 0)
    (h : ∀ i < p.natDegree, t * algebraMap R F (p.coeff i) ∈ w) :
    t * b ∈ w := by
  by_cases hb : b ∈ w
  · exact w.mul_mem _ _ ht hb
  have hn : b ≠ 0 := by rintro rfl; exact hb w.zero_mem
  have hi := (w.mem_or_inv_mem b).resolve_left hb
  rw [hp.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum] at he
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
    Polynomial.eval₂_X] at he
  have heq := eq_neg_of_add_eq_zero_left he
  have hx : t * b = t * b⁻¹ ^ p.natDegree * b ^ p.natDegree * b := by
      rw [mul_assoc t, cancel_pow hn (le_refl _), Nat.sub_self, pow_zero, mul_one]
  rw [hx]
  ·
    rw [heq, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    apply w.neg_mem
    apply sum_mem
    intro i hmem
    have hil := Finset.mem_range.mp hmem
    rw [show t * b⁻¹ ^ p.natDegree * (algebraMap R F (p.coeff i) * b ^ i) * b =
        t * algebraMap R F (p.coeff i) * (b⁻¹ ^ p.natDegree * b ^ (i+1)) by ring,
        cancel_pow hn hil]
    exact w.mul_mem _ _ (h i hil) (pow_mem hi _)

private theorem scaled {k F : Type} [Field k] [Finite k] [Field F] [Algebra (Polynomial k) F]
    (w : ValuationSubring F) (t : F) (q : Polynomial k)
    (h : ∀ j ≤ q.natDegree, t * (algebraMap (Polynomial k) F Polynomial.X) ^ j ∈ w) :
    t * algebraMap (Polynomial k) F q ∈ w := by
  rw [q.as_sum_range_C_mul_X_pow, map_sum, Finset.mul_sum]
  apply sum_mem
  intro j hj
  rw [map_mul, map_pow, mul_left_comm]
  exact w.mul_mem _ _ (constants w _) (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem bounds {k F : Type} [Field k] [Finite k] [Field F] [Algebra (Polynomial k) F]
    (b : F) (hb : IsIntegral (Polynomial k) b) :
    (∀ w : ValuationSubring F, algebraMap (Polynomial k) F Polynomial.X ∈ w → b ∈ w) ∧
    ∃ D : ℕ, ∀ w : ValuationSubring F, algebraMap (Polynomial k) F Polynomial.X ∉ w →
      (algebraMap (Polynomial k) F Polynomial.X)⁻¹ ^ D * b ∈ w := by
  obtain ⟨p, hp, he⟩ := hb
  constructor
  · intro w hx
    rw [← one_mul b]
    apply control w 1 b w.one_mem p hp he
    intro i _
    apply scaled
    intro j _
    rw [one_mul]
    exact pow_mem hx _
  · let D := (Finset.range p.natDegree).sup (fun i => (p.coeff i).natDegree)
    refine ⟨D, ?_⟩
    intro w hx
    have hinv := (w.mem_or_inv_mem _).resolve_left hx
    have hn : algebraMap (Polynomial k) F Polynomial.X ≠ 0 := by
      intro hz
      exact hx (hz.symm ▸ w.zero_mem)
    apply control w _ b (pow_mem hinv D) p hp he
    intro i hi
    apply scaled
    intro j hj
    have hdeg : (p.coeff i).natDegree ≤ D :=
      Finset.le_sup (f := fun l => (p.coeff l).natDegree) (Finset.mem_range.mpr hi)
    rw [cancel_pow hn (hj.trans hdeg)]
    exact pow_mem hinv _

end FFChart
