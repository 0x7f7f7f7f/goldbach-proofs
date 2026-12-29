import Mathlib

noncomputable section
open scoped Classical
open Polynomial
namespace ECO

private theorem ode_unique_eval {J S : Type} [Fintype J] [CommRing S] {d : ℕ}
    (A : Matrix J J S) (f g : J → Polynomial S)
    (h0 : ∀ i, (f i).coeff 0 = (g i).coeff 0)
    (hf : ∀ i, derivative (f i) = ∑ l, C (A i l) * f l)
    (hg : ∀ i, derivative (g i) = ∑ l, C (A i l) * g l)
    (hu : ∀ n : ℕ, n < d → IsUnit ((n : S) + 1)) (z : S) (hz : z ^ (d + 1) = 0) (i : J) :
    eval z (f i) = eval z (g i) := by
  -- The differential equation determines coefficients only up to the last invertible index.
  have hc (n : ℕ) (hn : n ≤ d) : ∀ j, (f j).coeff n = (g j).coeff n := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro j
      apply (hu n hn).mul_right_cancel
      rw [← coeff_derivative, ← coeff_derivative, hf, hg, finsetSum_coeff, finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro l _
      rw [coeff_C_mul, coeff_C_mul, ih (by omega)]
  have hd : X ^ (d + 1) ∣ f i - g i := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_sub, hc n (Nat.le_of_lt_succ hn), sub_self]
  obtain ⟨q, hq⟩ := hd
  rw [← sub_eq_zero, ← eval_sub, hq, eval_mul, eval_pow, eval_X, hz, zero_mul]

theorem matrix_ode_add {k J S : Type} [Field k] {p : ℕ} [CharP k p]
    [Fintype J] [DecidableEq J] [CommRing S] [Algebra k S]
    (hp : 0 < p) (M : Matrix J J (Polynomial k)) (N : Matrix J J k)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : ∀ i j, derivative (M i j) = ∑ l, C (N i l) * M l j)
    (z t : S) (hz : z ^ p = 0) :
    M.map (Polynomial.aeval (z + t)) = M.map (Polynomial.aeval z) * M.map (Polynomial.aeval t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let A := N.map (algebraMap k S)
  let P (i j : J) := (M i j).map (algebraMap k S)
  have hP (i j : J) : derivative (P i j) = ∑ l, C (A i l) * P l j := by
    simp only [P, A, derivative_map, hd, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Matrix.map_apply]
  have hP0 (i j : J) : (P i j).coeff 0 = if i = j then 1 else 0 := by
    have he : eval 0 (M i j) = if i = j then 1 else 0 := by
      simpa only [Matrix.map_apply, Matrix.one_apply] using
        congrArg (fun B : Matrix J J k => B i j) h0
    unfold P
    rw [coeff_map, coeff_zero_eq_eval_zero, he]
    split <;> simp
  have hu (n : ℕ) (hn : n < d) : IsUnit ((n : S) + 1) := by
    have hnz : ((n + 1 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k (d + 1)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (Nat.succ_lt_succ hn)
    simpa using (isUnit_iff_ne_zero.mpr hnz).map (algebraMap k S)
  ext i j
  -- The translated column and the product column have the same initial value at zero.
  let f (m : J) := taylor t (P m j)
  let g (m : J) := ∑ l, P m l * C (aeval t (M l j))
  have hfg (m : J) : (f m).coeff 0 = (g m).coeff 0 := by
    simp only [f, g, taylor_coeff_zero, finsetSum_coeff, coeff_mul_C, hP0]
    simp [P, eval_map_algebraMap, ite_mul]
  have hf (m : J) : derivative (f m) = ∑ l, C (A m l) * f l := by
    simp only [f, ← taylor_derivative, hP, map_sum, taylor_mul, taylor_C]
  have hg (m : J) : derivative (g m) = ∑ l, C (A m l) * g l := by
    simp only [g, derivative_sum, derivative_mul, derivative_C, mul_zero, add_zero,
      hP, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simpa only [f, g, taylor_eval, P, eval_map_algebraMap, eval_finsetSum, eval_mul,
    eval_C, Matrix.map_apply, Matrix.mul_apply] using ode_unique_eval A f g hfg hf hg hu z hz i

end ECO
