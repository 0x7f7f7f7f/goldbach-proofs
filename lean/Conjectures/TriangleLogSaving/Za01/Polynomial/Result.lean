import Conjectures.TriangleLogSaving.Za01.Polynomial.Uniqueness

open Asymptotics Bornology Filter
open scoped ComplexConjugate

namespace ZetaWindow

private theorem polynomial_growth_isBigO {n : ℕ} {P : ℂ → ℂ}
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n) :
    P =O[cobounded ℂ] (· ^ n) := by
  obtain ⟨C, hC, hb⟩ := hb
  refine isBigO_iff.mpr ⟨C * 2 ^ n, ?_⟩
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  calc
    ‖P z‖ ≤ C * (1 + ‖z‖) ^ n := hb z
    _ ≤ C * (2 * ‖z‖) ^ n := by
      rw [two_mul]
      gcongr
    _ = C * 2 ^ n * ‖z ^ n‖ := by rw [norm_pow, mul_pow, mul_assoc]

/- Pair consecutive exponents, including a zero coefficient above the degree bound. -/
private theorem sum_at_opposite_points (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), a k * z ^ k) +
      (∑ k ∈ Finset.range (2 * n), a k * (-z) ^ k) =
      2 * ∑ i ∈ Finset.range n, a (2 * i) * z ^ (2 * i) := by
  rw [← Finset.sum_add_distrib]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, pow_succ, pow_succ, (even_two_mul n).neg_pow]
    ring

theorem even_expansion {m : ℕ} {P : ℂ → ℂ} (hd : Differentiable ℂ P)
    (he : ∀ z, P (-z) = P z) (hr : ∀ x : ℝ, 1 ≤ x → star (P x) = P x)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ (2 * m)) :
    ∃ c : Fin (m + 1) → ℝ, ∀ z : ℂ, P z = ∑ i, (c i : ℂ) * z ^ (2 * i.val) := by
  obtain ⟨p, hdeg, hp⟩ :=
    hd.exists_eq_polynomial_eval_of_isBigO_pow (polynomial_growth_isBigO hb)
  let a : Fin (m + 1) → ℂ := fun i ↦ p.coeff (2 * i.val)
  have ha (z : ℂ) : P z = ∑ i, a i * z ^ (2 * i.val) := by
    have hn : p.natDegree < 2 * (m + 1) := by omega
    have hs := sum_at_opposite_points p.coeff z (m + 1)
    rw [← Polynomial.eval_eq_sum_range' hn z, ← Polynomial.eval_eq_sum_range' hn (-z),
      ← congrFun hp z, ← congrFun hp (-z), he z, ← two_mul,
      ← Fin.sum_univ_eq_sum_range] at hs
    exact mul_left_cancel₀ two_ne_zero hs
  have hc : ∀ i, conj (a i) - a i = 0 := by
    apply even_coeff_zero
    intro x hx
    have hs : conj (P x) = P x := hr x hx
    rw [ha, map_sum] at hs
    simp only [map_mul, map_pow, Complex.conj_ofReal] at hs
    simp only [sub_mul, Finset.sum_sub_distrib, hs, sub_self]
  refine ⟨fun i ↦ (a i).re, fun z ↦ ?_⟩
  rw [ha]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_eq_iff_re.mp (sub_eq_zero.mp (hc i))]

theorem even_independent {m : ℕ} {c : Fin (m + 1) → ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → (∑ i, (c i : ℂ) * (x : ℂ) ^ (2 * i.val)) = 0) :
    ∀ i, c i = 0 := by
  have hc := even_coeff_zero (a := fun i ↦ (c i : ℂ)) h
  exact fun i ↦ Complex.ofReal_eq_zero.mp (hc i)

end ZetaWindow
