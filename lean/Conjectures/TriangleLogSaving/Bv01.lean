import Mathlib

section
/-! A finite simultaneous approximation estimate for the quadratic sampling problem. -/

namespace BvDioph

private theorem sqrt_two_ge : (1:ℝ) ≤ Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]

private theorem pell_nonzero (p n : ℤ) (hp : p ≠ 0) : p^2 - 2*n^2 ≠ 0 := by
  intro he
  have hr : (p:ℝ)^2 - 2*(n:ℝ)^2 = 0 := by exact_mod_cast he
  by_cases hn : n = 0
  · simp [hn, hp] at he
  · have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hv : ((p:ℝ) / n)^2 = 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h0)]
      linarith
    have hg : Real.sqrt 2 = |(p:ℝ) / n| := by
      rw [← Real.sqrt_sq_eq_abs, hv]
    rw [abs_div, ← Int.cast_abs, ← Int.cast_abs] at hg
    exact (irrational_sqrt_two.ne_rational |p| |n|) hg

private theorem separated (p n : ℤ) (hp : p ≠ 0) :
    1 ≤ 6 * |(p:ℝ)| * |(p:ℝ) / Real.sqrt 2 - n| := by
  have hp1 : (1:ℝ) ≤ |(p:ℝ)| := by exact_mod_cast (Int.one_le_abs hp)
  let x := (p:ℝ) / Real.sqrt 2
  let y := x - n
  change (1:ℝ) ≤ 6 * |(p:ℝ)| * |y|
  by_cases h : 1 ≤ |y|
  · nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (p:ℝ))]
  have hsmall : |y| ≤ 1 := (lt_of_not_ge h).le
  have hx : |x| ≤ |(p:ℝ)| := by
    dsimp [x]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < Real.sqrt 2)]
    exact div_le_self (abs_nonneg _) sqrt_two_ge
  have hg : |2*x-y| ≤ 3*|(p:ℝ)| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hx2 : 2*x^2 = (p:ℝ)^2 := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hi : (p:ℝ)^2 - 2*(n:ℝ)^2 = 2 * y * (2*x-y) := by
    dsimp [y]
    linear_combination -hx2
  have hd : (1:ℝ) ≤ |(p:ℝ)^2 - 2*(n:ℝ)^2| := by
    exact_mod_cast Int.one_le_abs (pell_nonzero p n hp)
  rw [hi, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
  nlinarith [mul_le_mul_of_nonneg_left hg (abs_nonneg y)]

private theorem small_coeff (N q a D : ℝ) (p : ℤ)
    (hn : 0 < N) (hq : 1 ≤ q) (hA : 1/16 < |a| * N)
    (hD : 10000 ≤ D) (hQ : q * D ≤ 4 * N)
    (hP : |2 * a * q - p| * N * D ≤ 1) :
    p ≠ 0 ∧ |(p:ℝ)| * D ≤ 12 * |a| * N := by
  have hd : 0 < D := by linarith
  have hu : 1 < |a| * N * D := by
    calc
      _ < 1/16 * D := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hA.le hd.le
  have hq' : 0 ≤ q := by linarith
  have hv : |2 * a * q - p| < |a| := by
    rw [mul_assoc] at hP hu
    exact lt_of_mul_lt_mul_right (hP.trans_lt hu) (by positivity)
  have hx := abs_sub_abs_le_abs_sub (2*a*q) (p:ℝ)
  have hy := abs_sub_abs_le_abs_sub (p:ℝ) (2*a*q)
  rw [abs_sub_comm (p:ℝ)] at hy
  have hw : |2*a*q| = 2*|a| * q := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hq']
  have hl : |a| ≤ |a| * q := le_mul_of_one_le_right (abs_nonneg _) hq
  constructor
  · intro hp
    rw [hp, Int.cast_zero, sub_zero, hw] at hv
    linarith [abs_nonneg a]
  · have hh : |(p:ℝ)| ≤ 3 * |a| * q := by nlinarith
    calc
      _ ≤ 3 * |a| * q * D := mul_le_mul_of_nonneg_right hh hd.le
      _ = 3 * |a| * (q*D) := by ring
      _ ≤ 3 * |a| * (4*N) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring

private theorem approx_int (d r M N q p m a b D : ℝ)
    (hd : 1 ≤ d) (hr0 : 0 ≤ r) (hr : r ≤ d) (hn : 1 ≤ N) (hm : N ≤ M)
    (hq : 0 ≤ q) (hB : b * d = (2*r+1/Real.sqrt 2)*a)
    (hD : 10000 ≤ D) (hQ : q*D ≤ 4*N) (hP : |2*a*q-p| * N*D ≤ 1)
    (hT : |a*q^2+b*q-m| * N*D ≤ 100000*M) :
    |p/Real.sqrt 2 - (2*d*m-(d*q+2*r)*p)| * N * D ≤ 300000*d*M := by
  have hd' : 0 ≤ d := by linarith
  have hn' : 0 ≤ N := by linarith
  have hD' : 0 ≤ D := by linarith
  have hM : 1 ≤ M := hn.trans hm
  have h1 : q ≤ M := by nlinarith
  have hh : 1 / Real.sqrt 2 ≤ 1 := div_le_self (by norm_num) sqrt_two_ge
  let c := d*q + 2*r + 1/Real.sqrt 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c ≤ 4*d*M := by
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd', mul_le_mul_of_nonneg_left hM hd']
  have e : p/Real.sqrt 2 - (2*d*m-(d*q+2*r)*p) =
      2*d * (a*q^2+b*q-m) - c * (2*a*q-p) := by
    dsimp [c]
    linear_combination - 2*q * hB
  rw [e]
  calc
    _ ≤ (|2*d * (a*q^2+b*q-m)| + |c * (2*a*q-p)|) * N * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_sub _ _) hn') hD'
    _ = 2*d*(|a*q^2+b*q-m| * N*D)+c*(|2*a*q-p| * N*D) := by
      rw [abs_mul, abs_mul c, abs_of_nonneg hc, abs_of_nonneg (by positivity : 0 ≤ 2*d)]
      ring
    _ ≤ 2*d*(100000*M) + c*1 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hT (by positivity))
        (mul_le_mul_of_nonneg_left hP hc)
    _ ≤ _ := by nlinarith

/-- The two approximate integer linear relations obstruct a large multiplicity D. -/
theorem bound (d r M N q : ℕ) (p m : ℤ) (a b D : ℝ)
    (hd : 1 ≤ d) (hr : r ≤ d) (hn : 0 < N) (hm : N ≤ M) (hq : 0 < q)
    (hA : 1/16 < |a| * N)
    (hB : b * d = (2 * (r:ℝ) + 1 / Real.sqrt 2) * a)
    (hD : 10000 ≤ D)
    (hQ : (q:ℝ) * D ≤ 4 * N)
    (hP : |2 * a * q - p| * N * D ≤ 1)
    (hT : |a * (q:ℝ)^2 + b * q - m| * N * D ≤ 100000 * M) :
    D^2 ≤ 10000000000 * d * |a| * M := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hD' : 0 < D := by linarith
  obtain ⟨hp, hu⟩ := small_coeff N q a D p hn'
    (by exact_mod_cast (show 1 ≤ q from hq)) hA hD hQ hP
  let n : ℤ := 2*d*m - ((d:ℤ)*q + 2*r)*p
  have hz : |(p:ℝ)/Real.sqrt 2 - n| * N * D ≤ 300000*d*(M:ℝ) := by
    dsimp [n]
    push_cast
    exact approx_int d r M N q p m a b D (by exact_mod_cast hd) (by positivity)
      (by exact_mod_cast hr) (by exact_mod_cast (show 1 ≤ N from hn))
      (by exact_mod_cast hm) (by positivity) hB hD hQ hP hT
  have hs := separated p n hp
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤ (6 * |(p:ℝ)| * |(p:ℝ)/Real.sqrt 2 - n|) * (D^2 * N) :=
      le_mul_of_one_le_left (by positivity) hs
    _ = 6 * (|(p:ℝ)| * D) * (|(p:ℝ)/Real.sqrt 2 - n| * N * D) := by ring
    _ ≤ 6 * (12 * |a| * N) * (300000*d*(M:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hz
        (by positivity) (by positivity)
    _ = 21600000 * (d:ℝ) * |a| * M * N := by ring
    _ ≤ _ := by gcongr; norm_num

end BvDioph
end

section
/-!
# Quarter-power lower bound for quadratic sampling

For a Pell solution p² - 2b² = 1 we use the odd modulus q = 2p - 1.
The rational quadratic phase is exactly periodic and has complete sum of
norm √q.  The frequency p/(q√2) changes only its linear coefficient.
Successive complete blocks then differ by a common unit scalar close to 1.
-/

open Finset
open scoped ComplexConjugate

namespace BvLower

noncomputable section

private def e (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

private theorem e_norm (x : ℝ) : ‖e x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem e_zero : e 0 = 1 := by simp [e]

private theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem e_nat (n : ℕ) : e n = 1 := by
  unfold e
  rw [← Complex.exp_nat_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

private theorem e_pow (x : ℝ) (n : ℕ) : e (x * n) = (e x)^n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add]
  congr 1
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem e_close (x : ℝ) : ‖e x - 1‖ ≤ 8 * |x| := by
  unfold e
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * |2 * Real.pi * x / 2| := by
      exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * (Real.pi * |x|) := by
      rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring, abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (abs_nonneg x)]

private theorem geom_cancel {q h : ℕ} (hh : 0 < h) (hlt : h < q) :
    (∑ j ∈ range q, (e ((h : ℝ) / q))^j) = 0 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hroot : e ((h : ℝ) / q)^q = 1 := by
    rw [← e_pow, div_mul_cancel₀ _ hq, e_nat]
  have hne : e ((h : ℝ) / q) ≠ 1 := by
    have id : e ((h : ℝ) / q) =
        Complex.exp (2 * Real.pi * Complex.I * h / (q : ℂ)) := by
      unfold e
      congr 1
      push_cast
      ring
    rw [id]
    intro hw
    have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := h) (N := q)
      (by omega)).mp hw
    exact (not_le.mpr hlt) (Nat.le_of_dvd hh hd)
  have hg := geom_sum_mul (e ((h : ℝ) / q)) q
  rw [hroot, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)

private def base (p b q j : ℕ) : ℂ :=
  e (((p : ℝ) * ((j : ℝ) + 1)^2 + b * ((j : ℝ) + 1)) / q)

private theorem base_norm (p b q j : ℕ) : ‖base p b q j‖ = 1 :=
  e_norm _

private theorem base_period (p b q : ℕ) (hq : 0 < q) (j : ℕ) :
    base p b q (j + q) = base p b q j := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold base
  rw [show ((p : ℝ) * (((j + q : ℕ) : ℝ) + 1)^2 +
      b * (((j + q : ℕ) : ℝ) + 1)) / q =
      ((p : ℝ) * ((j : ℝ) + 1)^2 + b * ((j : ℝ) + 1)) / q +
      ((2 * p * (j+1) + p*q + b : ℕ) : ℝ) by
        push_cast
        field_simp
        ring, e_add, e_nat, mul_one]

private theorem base_shift_sum (p b q : ℕ) (hq : 0 < q) (j : ℕ) :
    (∑ h ∈ range q, base p b q (j+h)) = ∑ h ∈ range q, base p b q h := by
  have h := Finset.sum_range_add (base p b q) j q
  rw [Nat.add_comm j q, Finset.sum_range_add] at h
  have h' : (∑ x ∈ range j, base p b q (q + x)) = ∑ x ∈ range j, base p b q x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_comm, base_period p b q hq]
  rw [h', add_comm (∑ x ∈ range q, base p b q x)] at h
  exact (add_left_cancel h).symm

private theorem ac_zero (p b q : ℕ) (hq : 0 < q) (hp : 2*p = q+1)
    (h : ℕ) (hh : 0 < h) (hlt : h < q) :
    (∑ j ∈ range q, base p b q (j+h) * conj (base p b q j)) = 0 := by
  have hc : 2 * (p : ℝ) = q + 1 := by exact_mod_cast hp
  have hq' : (q : ℝ) ≠ 0 := by positivity
  let c : ℝ := ((p : ℝ) * (h : ℝ)^2 + (2 * p + b) * h) / q
  calc
    _ = ∑ j ∈ range q, e c * (e ((h : ℝ) / q))^j := by
      apply Finset.sum_congr rfl
      intro j _
      unfold base
      rw [← e_sub, ← e_pow, ← e_add]
      have hj : ((p : ℝ) * (((j+h : ℕ) : ℝ) + 1)^2 +
          b * (((j+h : ℕ) : ℝ) + 1)) / q -
          ((p : ℝ) * ((j : ℝ) + 1)^2 + b * ((j : ℝ) + 1)) / q =
          c + (h : ℝ) / q * j + ((h*j : ℕ) : ℝ) := by
        dsimp [c]
        push_cast
        field_simp
        linear_combination (h:ℝ) * j * hc
      rw [hj, e_add, e_nat, mul_one]
    _ = 0 := by rw [← Finset.mul_sum, geom_cancel hh hlt, mul_zero]

private theorem complete_norm (p b q : ℕ) (hq : 0 < q) (hp : 2*p = q+1) :
    ‖∑ j ∈ range q, base p b q j‖ = Real.sqrt q := by
  let s := ∑ j ∈ range q, base p b q j
  have hz : s * conj s = (q : ℂ) := by
    calc
      _ = ∑ j ∈ range q, ∑ h ∈ range q, base p b q (j+h) * conj (base p b q j) := by
        simp only [← Finset.sum_mul, base_shift_sum p b q hq, ← Finset.mul_sum,
          ← map_sum, s]
      _ = ∑ h ∈ range q, ∑ j ∈ range q, base p b q (j+h) * conj (base p b q j) :=
        Finset.sum_comm
      _ = ∑ j ∈ range q, base p b q (j+0) * conj (base p b q j) := by
        apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hq)
        intro h hmem hne
        exact ac_zero p b q hq hp h (Nat.pos_of_ne_zero hne) (mem_range.mp hmem)
      _ = (q : ℂ) := by simp [Complex.mul_conj', base_norm]
  rw [Complex.mul_conj'] at hz
  have hsq : ‖s‖^2 = (q : ℝ) := by exact_mod_cast hz
  change ‖s‖ = _
  rw [← hsq, Real.sqrt_sq (norm_nonneg s)]

private def tilted (p b q : ℕ) (δ : ℝ) (j : ℕ) : ℂ :=
  base p b q j * e (δ * ((j:ℝ)+1) / q)

private theorem sum_close {n : ℕ} (f g : ℕ → ℂ) {x : ℝ}
    (h : ∀ j ∈ range n, ‖f j - g j‖ ≤ x) :
    ‖∑ j ∈ range n, f j‖ ≤ ‖∑ j ∈ range n, g j‖ + n * x := by
  have hd : ‖(∑ j ∈ range n, f j) - ∑ j ∈ range n, g j‖ ≤ n * x := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (norm_sum_le _ _) ((Finset.sum_le_sum h).trans
      (by simp [Finset.sum_const, nsmul_eq_mul]))
  have h2 := norm_sub_norm_le (∑ j ∈ range n, f j) (∑ j ∈ range n, g j)
  linarith

private theorem first_block (p b q : ℕ) (δ : ℝ) (hq : 0 < q) (hp : 2*p = q+1)
    (hbig : 1024 ≤ q) (hδ : 0 ≤ δ) (hsmall : (p:ℝ)*δ ≤ 1) :
    Real.sqrt q / 2 ≤ ‖∑ j ∈ range q, tilted p b q δ j‖ := by
  have h : ∀ j ∈ range q, ‖base p b q j - tilted p b q δ j‖ ≤ 8 * δ := by
    intro j hj
    have hq' : (0 : ℝ) < q := by positivity
    have hj' : (j : ℝ) + 1 ≤ q := by
      exact_mod_cast Nat.succ_le_iff.mpr (mem_range.mp hj)
    rw [norm_sub_rev, tilted, ← mul_sub_one, norm_mul, base_norm, one_mul]
    refine (e_close _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hq').mpr (mul_le_mul_of_nonneg_left hj' hδ)) (by norm_num)
  have hk := sum_close _ _ h
  rw [complete_norm p b q hq hp] at hk
  have h1 : (32 : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hbig
  have hc : 2 * (p:ℝ) = q + 1 := by exact_mod_cast hp
  have hd := congrArg (fun y : ℝ => y * δ) hc
  linarith

private theorem complete_blocks (p b q : ℕ) (δ : ℝ) (hq : 0 < q) (m : ℕ) :
    (∑ j ∈ range (m*q), tilted p b q δ j) =
      (∑ k ∈ range m, e (δ * k)) * ∑ j ∈ range q, tilted p b q δ j := by
  have hb (k j : ℕ) : base p b q (k*q+j) = base p b q j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, base_period p b q hq, ih]
  have ht (k j : ℕ) : tilted p b q δ (k*q+j) = e (δ*k) * tilted p b q δ j := by
    have hq' : (q : ℝ) ≠ 0 := by positivity
    unfold tilted
    rw [hb, show δ * (((k*q+j : ℕ) : ℝ)+1) / q =
          δ * k + δ * ((j:ℝ)+1) / q by push_cast; field_simp; ring, e_add]
    ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, add_mul]
    simp only [ht, Finset.mul_sum]

private theorem slow_sum (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (h : 16 * (m:ℝ) * δ ≤ 1) :
    (m : ℝ) / 2 ≤ ‖∑ k ∈ range m, e (δ * k)‖ := by
  have hc : ∀ k ∈ range m, ‖(1 : ℂ) - e (δ * k)‖ ≤ (1:ℝ)/2 := by
    intro k hk
    rw [norm_sub_rev]
    refine (e_close _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hk).le
    nlinarith [mul_le_mul_of_nonneg_right hkm hδ]
  have hs := sum_close _ _ hc
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast] at hs
  linarith

private theorem block_bound (p b q m : ℕ) (δ : ℝ) (hq : 0 < q) (hp : 2*p = q+1)
    (hbig : 1024 ≤ q) (hδ : 0 ≤ δ) (hsmall : (p:ℝ)*δ ≤ 1)
    (hm : 0 < m) (hm' : 16*m ≤ p) :
    1 / (4 * Real.sqrt q) ≤
      ‖∑ j ∈ range (m*q), tilted p b q δ j‖ / ((m*q:ℕ) : ℝ) := by
  have hm0 : 16 * (m:ℝ) ≤ p := by exact_mod_cast hm'
  have hrot := slow_sum m δ hδ
    ((mul_le_mul_of_nonneg_right hm0 hδ).trans hsmall)
  rw [complete_blocks p b q δ hq, norm_mul, Nat.cast_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul hrot (first_block p b q δ hq hp hbig hδ hsmall)
      (by positivity) (by positivity)) (by positivity))
  have heq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by positivity)
  field_simp
  nlinarith

private theorem pell_large (L : ℕ) : ∃ p b : ℕ, L < p ∧ p^2 = 2*b^2 + 1 := by
  induction L with
  | zero => exact ⟨1, 0, by decide, by decide⟩
  | succ L ih =>
    obtain ⟨p, b, hgt, he⟩ := ih
    refine ⟨3*p+4*b, 2*p+3*b, by omega, ?_⟩
    nlinarith

private theorem pell_delta (p b : ℕ) (he : p^2 = 2*b^2 + 1) :
    0 ≤ (p:ℝ)/Real.sqrt 2 - b ∧
      (p:ℝ) * ((p:ℝ)/Real.sqrt 2 - b) ≤ 1 := by
  have hv : (p:ℝ)^2 = 2*(b:ℝ)^2 + 1 := by exact_mod_cast he
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1:ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hz : (p:ℝ) * (p:ℝ) - (Real.sqrt 2 * b)^2 = 1 := by
    rw [mul_pow, hr]
    nlinarith
  have hp : 0 ≤ (p:ℝ) - Real.sqrt 2 * b := by
    have hbn : 0 ≤ Real.sqrt 2 * b := by positivity
    nlinarith
  have hne : (0 : ℝ) < Real.sqrt 2 := by positivity
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hne).mpr (by linarith)), ?_⟩
  have hg := mul_nonneg hp (show 0 ≤ Real.sqrt 2 * b by positivity)
  field_simp
  nlinarith

private theorem frequency_mem (p q : ℕ) (hq : 0 < q)
    (hp : 2*p = q+1) (hbig : 1024 ≤ q) :
    1/4 ≤ (p:ℝ)/((q:ℝ)*Real.sqrt 2) ∧ (p:ℝ)/((q:ℝ)*Real.sqrt 2) ≤ 1/2 := by
  have h1 : 7/5 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hq' : (1024:ℝ) ≤ q := by exact_mod_cast hbig
  have hp' : 2 * (p:ℝ) = q + 1 := by exact_mod_cast hp
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) q)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) q)]

private theorem fourth_root (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (hs : q ≤ 64*m) :
    ((1:ℝ)/16) / ((m*q : ℕ) : ℝ)^((1:ℝ)/4) ≤ 1/(4*Real.sqrt q) := by
  let t := ((m*q : ℕ) : ℝ)^((1:ℝ)/4)
  have ht : 0 < t := by dsimp [t]; positivity
  have h4 : t^4 = (m:ℝ)*q := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_mul]
    norm_num
  have hl : (q:ℝ) ≤ 64*m := by exact_mod_cast hs
  have hle : (q:ℝ) ≤ 16 * t^2 := by
    have hq' : 0 < (q:ℝ) := by positivity
    have hqq : (q:ℝ)^2 ≤ 64*t^4 := by
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_right hl hq'.le]
    nlinarith [sq_nonneg (t^2)]
  have hsqrt : Real.sqrt q ≤ 4*t := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  change (1:ℝ)/16 / t ≤ _
  rw [div_le_div_iff₀ ht (by positivity)]
  linarith

private theorem phase_eq (p b q j : ℕ) (hq : 0 < q) :
    Complex.exp (Complex.I *
      (p / ((q:ℝ)*Real.sqrt 2) *
        (2*Real.pi*(((1*j+1 : ℕ):ℝ)+Real.sqrt 2 * ((1*j+1 : ℕ):ℝ)^2)) : ℝ)) =
      tilted p b q ((p:ℝ)/Real.sqrt 2 - b) j := by
  unfold tilted base
  rw [← e_add]
  unfold e
  congr 3
  push_cast
  have h1 : (q:ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The lower-bound half of BV01, with absolute constant 1/16. -/
theorem lower :
    let a := fun n : ℕ => 2*Real.pi*((n:ℝ)+Real.sqrt 2 * (n:ℝ)^2)
    let K := fun (d r M : ℕ) (w : ℝ) =>
      ‖∑ j ∈ Finset.range M, Complex.exp (Complex.I * (w*a (d*j+r) : ℝ))‖ / (M:ℝ)
    ∃ c : ℝ, 0 < c ∧
      (∀ L : ℕ, ∃ M : ℕ, L < M ∧ ∃ w : ℝ, 1/4 ≤ w ∧ w ≤ 1/2 ∧
        c/(M:ℝ)^((1:ℝ)/4) ≤ K 1 1 M w) := by
  refine ⟨1/16, by norm_num, ?_⟩
  intro L
  obtain ⟨p, b, hgt, he⟩ := pell_large (L+1024)
  let q := 2*p-1
  let m := p/16
  have hq : 0 < q := by dsimp [q]; omega
  have hp : 2*p = q+1 := by dsimp [q]; omega
  have hbig : 1024 ≤ q := by omega
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 16*m ≤ p := by dsimp [m]; omega
  have hs : q ≤ 64*m := by dsimp [m]; omega
  have hL : L < m*q := lt_of_lt_of_le (show L < q by omega)
    (Nat.le_mul_of_pos_left q hm)
  obtain ⟨hlo, hhi⟩ := frequency_mem p q hq hp hbig
  obtain ⟨hδ, hsmall⟩ := pell_delta p b he
  refine ⟨m*q, hL, (p:ℝ) / ((q:ℝ)*Real.sqrt 2), hlo, hhi, ?_⟩
  refine (fourth_root q m hq hm hs).trans ?_
  simpa only [phase_eq p b q _ hq] using
    (block_bound p b q m _ hq hp hbig hδ hsmall hm hm')

end

end BvLower
end

section
/-!
# Matching the phase of a short translation

A bound for every initial sum controls the change of each block under a
translation by q, after removing its constant phase. We compare the
translated rectangle with the original one by cancelling their overlap.
-/

namespace BvSync
noncomputable section
open Finset

def f (a b : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (a * (j:ℝ)^2 + b * (j:ℝ)) : ℝ))

def seg (a b : ℝ) (i n : ℕ) : ℂ := ∑ j ∈ Finset.range n, f a b (i+j)

private def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

private theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, mul_add]

private theorem e_int (p : ℤ) : e p = 1 := by
  unfold e
  rw [← Complex.exp_int_mul_two_pi_mul_I p]
  congr 1
  push_cast
  ring

private theorem e_diff (x y : ℝ) : ‖e x - e y‖ ≤ 8 * |x - y| := by
  rw [show e x - e y = (e (x-y)-1) * e y by
      rw [sub_mul, one_mul, ← e_add, sub_add_cancel],
    norm_mul, show ‖e y‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem e_sep (x : ℝ) : ∃ m : ℤ, 4 * |x - m| ≤ ‖e x - 1‖ := by
  let m := ⌊x + 1/2⌋
  refine ⟨m, ?_⟩
  let t : ℝ := x - m
  have ht : |t| ≤ 1 / 2 := by
    have h₁ : (m:ℝ) ≤ x + 1/2 := Int.floor_le _
    have h₂ : x + 1/2 < (m:ℝ) + 1 := Int.lt_floor_add_one _
    unfold t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : e x = e t := by
    calc
      e x = e ((x - m) + m) := by rw [sub_add_cancel]
      _ = e t := by rw [e_add, e_int, mul_one]
  change 4 * |t| ≤ _
  rw [he, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_mul, Nat.abs_ofNat]
  have hs := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |t|)
    (by nlinarith [Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * |t|) = 2 * |t| by field_simp] at hs
  have habs : |Real.sin (Real.pi * |t|)| = |Real.sin (Real.pi * t)| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
  rw [← habs]
  linarith [le_abs_self (Real.sin (Real.pi * |t|))]

private theorem translate (a b : ℝ) (q j : ℕ) (p : ℤ) :
    f a b (j + q) =
      e (a * (q:ℝ)^2 + b*q + (2*a*q - p) * j) * f a b j := by
  change e (a * ((j + q : ℕ) : ℝ)^2 + b * ((j + q : ℕ) : ℝ)) =
    _ * e (a * (j:ℝ)^2 + b*j)
  rw [← e_add]
  have he := e_int (p * j)
  rw [← mul_one (e (_ + _ + _) ), ← he, ← e_add]
  congr 1
  push_cast
  ring

private theorem seg_succ (a b : ℝ) (i n : ℕ) :
    seg a b i (n+1) = seg a b i n + f a b (i+n) := sum_range_succ _ _

/-- Abel summation with the phase sampled at the right endpoint. -/
private theorem running (a b U : ℝ) (i q n : ℕ) (p : ℤ)
    (hs : ∀ j : ℕ, j ≤ n → ‖seg a b i j‖ ≤ U) :
    ‖seg a b (i+q) n -
        e (a * (q:ℝ)^2 + b*q + (2*a*q - p) * (i+n : ℕ)) * seg a b i n‖ ≤
      n * (8 * |2*a*q - p| * U) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    let θ := a * (q:ℝ)^2 + b*q
    let η := 2*a*q - p
    let z (k : ℕ) := e (θ + η * (i+k : ℕ))
    have hstep : ‖z n - z (n+1)‖ ≤ 8 * |η| := by
      refine (e_diff _ _).trans ?_
      rw [show θ + η * (i+n : ℕ) - (θ + η * (i+(n+1) : ℕ)) = -η by
        push_cast
        ring, abs_neg]
    have hnew : seg a b (i+q) (n+1) - z (n+1) * seg a b i (n+1) =
        (seg a b (i+q) n - z n * seg a b i n) +
          (z n - z (n+1)) * seg a b i (n+1) := by
      rw [seg_succ, seg_succ, show i+q+n = i+n+q by omega,
        show f a b (i+n+q) = z n * f a b (i+n) from translate a b q (i+n) p]
      ring
    change ‖seg a b (i+q) (n+1) - z (n+1) * seg a b i (n+1)‖ ≤ _
    rw [hnew]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (ih (fun j hj => hs j (by omega)))
        (show ‖(z n - z (n+1)) * seg a b i (n+1)‖ ≤ 8 * |η| * U from ?_)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul hstep (hs _ le_rfl) (norm_nonneg _) (by positivity)
    · rw [Nat.cast_succ, add_mul, one_mul]

private theorem block (a b U : ℝ) (i q n M : ℕ) (p : ℤ)
    (hu : 0 < U) (hm : i+n ≤ M) (hs : ∀ j : ℕ, j ≤ n → ‖seg a b i j‖ ≤ U) :
    ‖seg a b (i+q) n - e (a * (q:ℝ)^2 + b*q) * seg a b i n‖ ≤
      16 * M * |2*a*q - p| * U := by
  let θ := a * (q:ℝ)^2 + b*q
  let η := 2*a*q - p
  have hz : ‖e (θ + η * (i+n : ℕ)) - e θ‖ ≤ 8 * |η| * (i+n : ℕ) := by
    refine (e_diff _ _).trans ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (i+n : ℕ)),
      mul_assoc]
  have hd : ‖(e (θ + η * (i+n : ℕ)) - e θ) * seg a b i n‖ ≤
      8 * |η| * (i+n : ℕ) * U := by
    rw [norm_mul]
    exact mul_le_mul hz (hs _ le_rfl) (norm_nonneg _) (by positivity)
  have he : seg a b (i+q) n - e θ * seg a b i n =
      (seg a b (i+q) n - e (θ + η * (i+n : ℕ)) * seg a b i n) +
      (e (θ + η * (i+n : ℕ)) - e θ) * seg a b i n := by ring
  change ‖seg a b (i+q) n - e θ * seg a b i n‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (running a b U i q n p hs) hd).trans ?_)
  calc
    _ ≤ (M:ℝ) * (8 * |η| * U) + 8 * |η| * M * U := by
      change (n:ℝ) * (8 * |η| * U) + 8 * |η| * (i+n : ℕ) * U ≤ _
      gcongr
      omega
    _ = _ := by unfold η; ring

private theorem sum_bound (g : ℕ → ℂ) (k : ℕ) (U : ℝ) (hg : ∀ j < k, ‖g j‖ ≤ U) :
    ‖∑ j ∈ range k, g j‖ ≤ k * U := by
  have h := norm_sum_le_of_le (range k) (f := g) (n := fun _ => U)
    (fun j hj => hg j (mem_range.mp hj))
  simpa using h

/-- Only the two boundary strips and the accumulated changes remain. -/
private theorem rectangle (S : ℕ → ℂ) (z : ℂ) (H q : ℕ) (U Y : ℝ)
    (hs : ∀ v < H+q, ‖S v‖ ≤ U) (hy : ∀ v < H, ‖S (q+v) - z * S v‖ ≤ Y) :
    ‖z - 1‖ * ‖∑ v ∈ range H, S v‖ ≤ 2 * q * U + H * Y := by
  have hed : (∑ v ∈ range H, S (q+v)) - ∑ v ∈ range H, S v =
      (∑ v ∈ range q, S (H+v)) - ∑ v ∈ range q, S v := by
    have h := sum_range_add S q H
    rw [Nat.add_comm q H, sum_range_add S H q] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← h, add_comm])
  have he : ‖(∑ v ∈ range H, S (q+v)) - ∑ v ∈ range H, S v‖ ≤ 2 * q * U := by
    rw [hed]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (sum_bound (fun v => S (H+v)) q U (fun v hv => hs _ (by omega)))
      (sum_bound S q U (fun v hv => hs _ (by omega)))).trans ?_
    exact le_of_eq (by ring)
  have hf := sum_bound (fun v => S (q+v) - z * S v) H Y hy
  rw [sum_sub_distrib, ← mul_sum] at hf
  rw [← norm_mul, sub_mul, one_mul]
  let T := ∑ v ∈ range H, S (q+v)
  let R := ∑ v ∈ range H, S v
  change ‖z * R - R‖ ≤ _
  rw [show z * R - R = (T - R) - (T - z * R) by ring]
  exact (norm_sub_le _ _).trans (add_le_add he hf)

private theorem scale (U D M N H q t η : ℝ)
    (hu : 0 < U) (hd : 0 ≤ D) (hn : 0 ≤ N) (hm : N ≤ M) (hh : 0 < H)
    (hQ : q * D ≤ 512 * H) (hP : η * N * D ≤ 1)
    (h : 4 * t * (H * U / 2) ≤ 2 * q * U + H * (16 * M * η * U)) :
    t * N * D ≤ 100000 * M := by
  have hm0 := hn.trans hm
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * H * U)).mp
  calc
    _ = 4 * t * (H * U / 2) * (N * D) := by ring
    _ ≤ (2 * q * U + H * (16 * M * η * U)) * (N * D) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * (q * D) * N * U + 16 * H * M * U * (η * N * D) := by ring
    _ ≤ 2 * (512 * H) * M * U + 16 * H * M * U * 1 := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ M * H * U by positivity]

theorem bound (a b U D : ℝ) (M i N H A q : ℕ) (p : ℤ)
    (hu : 0 < U) (hd : 10000 ≤ D) (hi : i + N ≤ M) (he : A + 2 * H = N)
    (hh : 0 < H) (hn : N ≤ 128 * H) (hq : 0 < q) (hQ : (q:ℝ) * D ≤ 4 * N)
    (hP : |2 * a * q - p| * N * D ≤ 1)
    (hseg : ∀ k n : ℕ, k + n ≤ M → n ≤ N → ‖seg a b k n‖ ≤ U)
    (hrect : (H:ℝ) * U / 2 ≤ ‖∑ v ∈ Finset.range H, seg a b (i+v) A‖) :
    ∃ m : ℤ, |a * (q:ℝ)^2 + b * q - m| * N * D ≤ 100000 * M := by
  have hQ' : (q:ℝ) * D ≤ 512 * H := by
    linarith only [hQ, show (N:ℝ) ≤ 128 * H by exact_mod_cast hn]
  have hqH : q ≤ H := by
    have ht : (512:ℝ) * q ≤ 512 * H := by
      rw [mul_comm 512 (q:ℝ)]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hd] : 512 ≤ D)
        (by positivity : (0:ℝ) ≤ q)).trans hQ'
    exact_mod_cast (le_of_mul_le_mul_left ht (by norm_num : (0:ℝ) < 512))
  let θ := a * (q:ℝ)^2 + b * q
  let S (v : ℕ) := seg a b (i+v) A
  have hs (v : ℕ) (hv : v < H+q) : ‖S v‖ ≤ U := hseg _ _ (by omega) (by omega)
  have hy (v : ℕ) (hv : v < H) :
      ‖S (q+v) - e θ * S v‖ ≤ 16 * M * |2*a*q - p| * U := by
    unfold S
    rw [show i+(q+v) = i+v+q by omega]
    exact block a b U (i+v) q A M p hu (by omega)
      (fun j hj => hseg _ _ (by omega) (by omega))
  obtain ⟨m, ht⟩ := e_sep θ
  refine ⟨m, scale U D M N H q |θ-m| |2*a*q - p| hu
    (by linarith only [hd]) (by positivity) (by exact_mod_cast (show N ≤ M by omega))
    (by positivity) hQ' hP ?_⟩
  exact (mul_le_mul ht hrect (by positivity) (norm_nonneg _)).trans
    (rectangle S (e θ) H q U _ hs hy)

end
end BvSync
end

section
namespace BvMass
noncomputable section

def rho (x : ℝ) := x - (⌊x+1/2⌋ : ℝ)
def tag (N : ℕ) (x : ℝ) : ℕ := ⌊8 * (N:ℝ) * |rho x|⌋₊
def wt (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

private lemma wt_sq (k : ℕ) : wt k ^ 2 ≤ 2 * wt k - 2 * wt (k+1) := by
  unfold wt
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma wt_sum (K : ℕ) : ∑ k ∈ Finset.range K, wt k ^ 2 ≤ 2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range K, (2 * wt k - 2 * wt (k+1)) :=
      Finset.sum_le_sum (fun k _ => wt_sq k)
    _ = 2 * wt 0 - 2 * wt K := Finset.sum_range_sub' (fun k => 2 * wt k) K
    _ ≤ 2 := by
      have h : 0 < wt K := by unfold wt; positivity
      rw [show wt 0 = 1 by norm_num [wt]]
      linarith

private lemma biggest (T : Finset ℤ) (g : ℤ → ℕ) :
    ∃ k : ℕ, ∑ t ∈ T, wt (g t) ^ 2 ≤ 2 * ((T.filter fun t => g t = k).card : ℝ) := by
  let K := T.sup g + 1
  let B (k : ℕ) := T.filter fun t => g t = k
  have hK : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.range K) (fun i => (B i).card) hK
  have hg : ∀ t ∈ T, g t ∈ Finset.range K :=
    fun _ ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup ht))
  refine ⟨k, ?_⟩
  calc
    _ = ∑ j ∈ Finset.range K, ∑ t ∈ B j, wt (g t) ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to hg (fun t => wt (g t) ^ 2)).symm
    _ ≤ ∑ j ∈ Finset.range K, wt j ^ 2 * ((B k).card : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hb : ((B j).card : ℝ) ≤ ((B k).card : ℝ) := by exact_mod_cast hk j hj
      calc
        _ = ∑ _t ∈ B j, wt j ^ 2 := Finset.sum_congr rfl fun t ht => by
          rw [(Finset.mem_filter.mp ht).2]
        _ = wt j ^ 2 * ((B j).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ 2 * ((B k).card : ℝ) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (wt_sum K) (Nat.cast_nonneg _)

private lemma half (B : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ∃ S : Finset ℤ, S ⊆ B ∧ (∀ x ∈ S, ∀ y ∈ S, P x ↔ P y) ∧ B.card ≤ 2 * S.card := by
  let U := B.filter P
  let V := B.filter (fun x => ¬ P x)
  have hcard : U.card + V.card = B.card := Finset.card_filter_add_card_filter_not P
  rcases le_total V.card U.card with h | h
  · refine ⟨U, Finset.filter_subset _ _, ?_, by omega⟩
    intro x hx y hy
    exact iff_of_true (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · refine ⟨V, Finset.filter_subset _ _, ?_, by omega⟩
    intro x hx y hy
    exact iff_of_false (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

private lemma close {N : ℕ} (hn : 0 < N) (x y : ℝ) (h : tag N x = tag N y)
    (hs : 0 ≤ rho x ↔ 0 ≤ rho y) :
    |rho x - rho y| ≤ 1 / (8 * (N:ℝ)) := by
  have hfloor (z : ℝ) : (tag N z : ℝ) ≤ 8 * (N:ℝ) * |rho z| ∧
      8 * (N:ℝ) * |rho z| < (tag N z : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hx := hfloor x
  have hy := hfloor y
  rw [h] at hx
  have ha : |rho x - rho y| = abs (|rho x| - |rho y|) := by
    by_cases hx' : 0 ≤ rho x
    · rw [abs_of_nonneg hx', abs_of_nonneg (hs.mp hx')]
    · have hy' := mt hs.mpr hx'
      rw [abs_of_neg (lt_of_not_ge hx'), abs_of_neg (lt_of_not_ge hy'),
        show -rho x - -rho y = -(rho x - rho y) by ring, abs_neg]
  rw [ha, abs_sub_le_iff]
  have hh : 0 < 8 * (N:ℝ) := by positivity
  constructor <;> rw [le_div_iff₀ hh] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem bound (a : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc (-(N:ℤ)) N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∃ m : ℤ,
        |2 * a * ((x:ℝ) - (y:ℝ)) - (m:ℝ)| ≤ 1 / (8 * (N:ℝ))) ∧
      ∑ t ∈ Finset.Icc (-(N:ℤ)) N, (wt (tag N (2 * a * t)))^2 ≤ 4 * (S.card:ℝ) := by
  let T := Finset.Icc (-(N:ℤ)) N
  let f (x : ℤ) := 2 * a * x
  let g (x : ℤ) := tag N (f x)
  obtain ⟨k, hk⟩ := biggest T g
  let B := T.filter fun x => g x = k
  obtain ⟨S, hS, hs, hcard⟩ := half B (fun x => 0 ≤ rho (f x))
  refine ⟨S, hS.trans (Finset.filter_subset _ _), ?_, ?_⟩
  · intro x hx y hy
    have htag : tag N (f x) = tag N (f y) :=
      (Finset.mem_filter.mp (hS hx)).2.trans (Finset.mem_filter.mp (hS hy)).2.symm
    refine ⟨⌊f x + 1 / 2⌋ - ⌊f y + 1 / 2⌋, ?_⟩
    rw [Int.cast_sub, show 2 * a * ((x:ℝ) - y) -
        ((⌊f x + 1 / 2⌋ : ℝ) - (⌊f y + 1 / 2⌋ : ℝ)) = rho (f x) - rho (f y) by
      unfold rho; rw [mul_sub]; unfold f; ring]
    exact close hn _ _ htag (hs x hx y hy)
  · have hcard' : (B.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcard
    exact hk.trans (show 2 * (B.card : ℝ) ≤ 4 * (S.card : ℝ) by linarith)

end
end BvMass
end

section
namespace BvShort
noncomputable section

private def e (t : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * t : ℝ))

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e_sub_int (x : ℝ) (k : ℤ) : e (x - k) = e x := by
  unfold e
  rw [mul_sub, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
      show Complex.I * (↑(2 * Real.pi * (k : ℝ)) : ℂ) =
        ↑k * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma e_conj (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  simp [map_ofNat]

private lemma chord (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h : e x - 1 = (e (x / 2) - e (-(x / 2))) * e (x / 2) := by
    rw [sub_mul, ← e_add, ← e_add, show x / 2 + x / 2 = x by ring, neg_add_cancel]
    simp [e]
  have hhalf (u : ℝ) : e (u / 2) = (Real.cos (Real.pi * u) : ℂ)
      + (Real.sin (Real.pi * u) : ℂ) * Complex.I := by
    unfold e
    rw [mul_comm Complex.I, show 2 * Real.pi * (u / 2) = Real.pi * u by ring,
      Complex.exp_ofReal_mul_I]
  rw [h, norm_mul, norm_e, mul_one, ← neg_div, hhalf, hhalf, mul_neg, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg, show ∀ c s : ℂ, c + s * Complex.I -
      (c + -s * Complex.I) = 2 * s * Complex.I from fun _ _ => by ring]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  norm_num

private lemma chord_lb (x : ℝ) (hx : |x| ≤ 3/4) : |x| ≤ ‖e x - 1‖ := by
  rw [chord]
  have habs : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * |x|)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
  rw [habs]
  have hab := abs_nonneg x
  by_cases h : |x| ≤ 1/2
  · have hs := Real.le_sin_mul (x := 2 * |x|) (by linarith) (by linarith)
    rw [show Real.pi / 2 * (2 * |x|) = Real.pi * |x| by ring] at hs
    linarith [le_abs_self (Real.sin (Real.pi * |x|))]
  · have hs := Real.le_sin_mul (x := 2 * (1 - |x|)) (by linarith) (by linarith)
    rw [show Real.pi / 2 * (2 * (1 - |x|)) = Real.pi - Real.pi * |x| by ring,
      Real.sin_pi_sub] at hs
    linarith [le_abs_self (Real.sin (Real.pi * |x|))]

private lemma e_lip (x y : ℝ) (h : x ≤ y) : ‖e y - e x‖ ≤ 8 * (y - x) := by
  rw [show e y - e x = (e (y - x) - 1) * e x by
    rw [sub_mul, ← e_add, sub_add_cancel, one_mul], norm_mul, norm_e, mul_one, chord]
  have hs := Real.abs_sin_le_abs (x := Real.pi * (y-x))
  rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h))] at hs
  nlinarith [mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) (sub_nonneg.mpr h)]

private lemma e_ne {x : ℝ} (hx : |x| ≤ 3/4) (h : 0 < |x|) : e x - 1 ≠ 0 :=
  norm_ne_zero_iff.mp (lt_of_lt_of_le h (chord_lb x hx)).ne'

private lemma inv_diff {x y : ℝ} (hx : |x| ≤ 3/4) (hy : |y| ≤ 3/4)
    (hx' : 0 < |x|) (hy' : 0 < |y|) (h : x ≤ y) :
    ‖(e x - 1)⁻¹ - (e y - 1)⁻¹‖ ≤ 8 * (y - x) / (|x| * |y|) := by
  rw [inv_sub_inv (e_ne hx hx') (e_ne hy hy'), sub_sub_sub_cancel_right, norm_div,
      norm_mul]
  exact div_le_div₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (e_lip x y h)
    (mul_pos hx' hy') (mul_le_mul (chord_lb x hx) (chord_lb y hy) hy'.le (norm_nonneg _))

-- Away from zero Z gives a telescoping multiplier. P bounds the cumulative
-- variation there and pays for the terms in the central interval separately.
private def Z (d x : ℝ) : ℂ := if |x| ≤ d then 0 else (e x - 1)⁻¹
private def P (d x : ℝ) : ℝ :=
  if x < -d then 8 / (-x) else if d < x then 24 / d - 8 / x else
    12 / d + x / (2 * d ^ 2)

private lemma norm_Z {d x : ℝ} (hd : 0 < d) (hx : |x| ≤ 3/4) :
    ‖Z d x‖ ≤ 1 / d := by
  unfold Z
  split
  · simp only [norm_zero]; positivity
  · rename_i h
    rw [norm_inv, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hd ((le_of_not_ge h).trans (chord_lb x hx))

private lemma P_left {d x : ℝ} (hd : 0 < d) (hx : x < -d) :
    0 ≤ P d x ∧ P d x ≤ 8 / d := by
  rw [P, ite_eq_left hx]
  have hx' : d ≤ -x := by linarith
  exact ⟨div_nonneg (by norm_num) (hd.le.trans hx'),
    div_le_div_of_nonneg_left (by norm_num) hd hx'⟩

private lemma P_right {d x : ℝ} (hd : 0 < d) (hx : d < x) :
    16 / d ≤ P d x ∧ P d x ≤ 24 / d := by
  rw [P, ite_eq_right (show ¬x < -d by linarith), ite_eq_left hx]
  have h : 8 / x ≤ 8 / d := div_le_div_of_nonneg_left (by norm_num) hd hx.le
  have h' : 0 ≤ 8 / x := div_nonneg (by norm_num) (hd.trans hx).le
  constructor
  · rw [show (16 : ℝ) / d = 24 / d - 8 / d by ring]
    exact sub_le_sub_left h _
  · exact sub_le_self _ h'

private lemma P_mid {d x : ℝ} (hd : 0 < d) (hx : -d ≤ x) (hx' : x ≤ d) :
    11 / d ≤ P d x ∧ P d x ≤ 13 / d := by
  rw [P, ite_eq_right (not_lt.mpr hx), ite_eq_right (not_lt.mpr hx')]
  constructor <;> field_simp <;> linarith

private lemma P_bounds {d : ℝ} (hd : 0 < d) (x : ℝ) :
    0 ≤ P d x ∧ P d x ≤ 24 / d := by
  rcases lt_or_ge x (-d) with h | h
  · exact ⟨(P_left hd h).1, (P_left hd h).2.trans (by gcongr; norm_num)⟩
  rcases lt_or_ge d x with h' | h'
  · exact ⟨le_trans (by positivity) (P_right hd h').1, (P_right hd h').2⟩
  exact ⟨le_trans (by positivity) (P_mid hd h h').1,
    (P_mid hd h h').2.trans (by gcongr; norm_num)⟩

private lemma cross {d x y : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hx : |x| ≤ 3/4) (hy : |y| ≤ 3/4) (h : 3 / d ≤ P d y - P d x) :
    ‖1 - (Z d y * e x - Z d x)‖ ≤ P d y - P d x := by
  have hone : 1 ≤ 1 / d := (le_div_iff₀ hd).mpr (by simpa)
  calc
    _ ≤ ‖(1 : ℂ)‖ + (‖Z d y * e x‖ + ‖Z d x‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ 3 / d := by
      rw [norm_one, norm_mul, norm_e, mul_one, show (3:ℝ) / d = 1 / d + (1 / d + 1 / d) by ring]
      exact add_le_add hone (add_le_add (norm_Z hd hy) (norm_Z hd hx))
    _ ≤ _ := h

private lemma outside {d x y : ℝ} (hd : 0 < d)
    (hx : |x| ≤ 3/4) (hy : |y| ≤ 3/4) (h : x ≤ y)
    (hxd : d < |x|) (hyd : d < |y|) :
    ‖1 - (Z d y * e x - Z d x)‖ ≤ 8 * (y - x) / (|x| * |y|) := by
  have hx' := hd.trans hxd
  have hy' := hd.trans hyd
  rw [Z, Z, ite_eq_right (not_le.mpr hyd), ite_eq_right (not_le.mpr hxd)]
  have he : (e x - 1)⁻¹ * (e x - 1) = 1 := inv_mul_cancel₀ (e_ne hx hx')
  rw [show 1 - ((e y - 1)⁻¹ * e x - (e x - 1)⁻¹) =
    ((e x - 1)⁻¹ - (e y - 1)⁻¹) * e x by linear_combination -he, norm_mul, norm_e, mul_one]
  exact inv_diff hx hy hx' hy' h

private lemma step {d x y : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hx : |x| ≤ 3/4) (hy : |y| ≤ 3/4) (hstep : y - x = 2 * d ^ 2) :
    ‖1 - (Z d y * e x - Z d x)‖ ≤ P d y - P d x := by
  have h : x ≤ y := sub_nonneg.mp (hstep.symm ▸ (by positivity : 0 ≤ 2 * d ^ 2))
  rcases lt_or_ge x (-d) with xl | xn
  · rcases lt_or_ge y (-d) with yl | yn
    · have ax : |x| = -x := abs_of_neg (by linarith)
      have ay : |y| = -y := abs_of_neg (by linarith)
      refine (outside hd hx hy h (by rw [ax]; linarith) (by rw [ay]; linarith)).trans ?_
      rw [ax, ay, P, P, ite_eq_left yl, ite_eq_left xl]
      have x0 : x ≠ 0 := by linarith
      have y0 : y ≠ 0 := by linarith
      exact le_of_eq (by field_simp; ring)
    · apply cross hd hd' hx hy
      have hylo : 11 / d ≤ P d y := by
        rcases lt_or_ge d y with yr | ym
        · exact le_trans (by gcongr; norm_num) (P_right hd yr).1
        · exact (P_mid hd yn ym).1
      rw [show (3:ℝ) / d = 11 / d - 8 / d by ring]
      exact sub_le_sub hylo (P_left hd xl).2
  · rcases lt_or_ge d x with xr | xm
    · have yr := xr.trans_le h
      have ax : |x| = x := abs_of_pos (hd.trans xr)
      have ay : |y| = y := abs_of_pos (hd.trans yr)
      refine (outside hd hx hy h (by rwa [ax]) (by rwa [ay])).trans ?_
      rw [ax, ay, P, P, ite_eq_right (show ¬ y < -d by linarith),
        ite_eq_right (not_lt.mpr xn), ite_eq_left yr, ite_eq_left xr]
      have x0 := (hd.trans xr).ne'
      have y0 := (hd.trans yr).ne'
      exact le_of_eq (by field_simp; ring)
    · rcases lt_or_ge d y with yr | ym
      · apply cross hd hd' hx hy
        rw [show (3:ℝ) / d = 16 / d - 13 / d by ring]
        exact sub_le_sub (P_right hd yr).1 (P_mid hd xn xm).2
      · have yn := xn.trans h
        rw [Z, Z, ite_eq_left (abs_le.mpr ⟨yn, ym⟩), ite_eq_left (abs_le.mpr ⟨xn, xm⟩),
          zero_mul, sub_zero, sub_zero, norm_one, P, P, ite_eq_right (not_lt.mpr yn),
          ite_eq_right (not_lt.mpr xn), ite_eq_right (not_lt.mpr ym),
          ite_eq_right (not_lt.mpr xm)]
        field_simp
        linarith

private def q (a b : ℝ) (j : ℕ) := e (a * (j : ℝ)^2 + b * (j : ℝ))

-- Rounding the initial phase increment puts every increment in [-3/4,3/4].
-- Subtracting the discrete derivative of z costs at most the increase of P.
private lemma short {a : ℝ} (b : ℝ) (n : ℕ) (ha : 0 < a) (ha' : a ≤ 1)
    (han : a * n ≤ 1/8) : ‖∑ j ∈ Finset.range n, q a b j‖ ≤ 26 / Real.sqrt a := by
  let d := Real.sqrt a
  let u (j : ℕ) := 2*a*j + a + b - (round (a + b) : ℝ)
  let z (j : ℕ) := Z d (u j) * q a b j
  have hd : 0 < d := Real.sqrt_pos.2 ha
  have hd' : d ≤ 1 := Real.sqrt_le_one.2 ha'
  have hu (j : ℕ) (hj : j ≤ n) : |u j| ≤ 3/4 := by
    have hj' : a * (j:ℝ) ≤ a * n := by gcongr
    have hj0 : 0 ≤ a * (j:ℝ) := by positivity
    have hr := abs_le.mp (abs_sub_round (a + b))
    unfold u
    exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hz (j : ℕ) (hj : j ≤ n) : ‖z j‖ ≤ 1 / d := by
    unfold z q
    rw [norm_mul, norm_e, mul_one]
    exact norm_Z hd (hu j hj)
  have hdiff (j : ℕ) : q a b (j+1) = e (u j) * q a b j := by
    unfold q u
    rw [e_sub_int, ← e_add]
    congr 1
    push_cast
    ring
  have hs (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖q a b j - (z (j+1) - z j)‖ ≤ P d (u (j+1)) - P d (u j) := by
    rw [show q a b j - (z (j+1) - z j) =
      (1 - (Z d (u (j+1)) * e (u j) - Z d (u j))) * q a b j by
        unfold z; rw [hdiff]; ring,
      norm_mul, show ‖q a b j‖ = 1 from norm_e _, mul_one]
    have hj' := Finset.mem_range.mp hj
    apply step hd hd' (hu j hj'.le) (hu (j+1) hj')
    unfold d u
    rw [Real.sq_sqrt ha.le]
    push_cast
    ring
  calc
    _ = ‖(∑ j ∈ Finset.range n, (q a b j - (z (j+1) - z j))) + (z n - z 0)‖ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub, sub_add_cancel]
    _ ≤ ‖∑ j ∈ Finset.range n, (q a b j - (z (j+1) - z j))‖ + ‖z n - z 0‖ :=
      norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.range n, (P d (u (j+1)) - P d (u j))) + (1 / d + 1 / d) := by
      exact add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hs))
        ((norm_sub_le _ _).trans (add_le_add (hz n le_rfl) (hz 0 (Nat.zero_le _))))
    _ ≤ 26 / d := by
      rw [Finset.sum_range_sub (fun j => P d (u j)),
        show (26:ℝ) / d = 24 / d - 0 + (1 / d + 1 / d) by ring]
      exact add_le_add (sub_le_sub (P_bounds hd _).2 (P_bounds hd _).1) le_rfl

private lemma split_sum (a b : ℝ) (m k : ℕ) :
    ‖∑ j ∈ Finset.range (m + k), q a b j‖ ≤
      ‖∑ j ∈ Finset.range m, q a b j‖ +
      ‖∑ j ∈ Finset.range k, q a (2*a*m+b) j‖ := by
  have h (j : ℕ) : q a b (m + j) = q a b m * q a (2*a*m+b) j := by
    unfold q
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_range_add]
  refine (norm_add_le _ _).trans ?_
  simp only [h, ← Finset.mul_sum, norm_mul, show ‖q a b m‖ = 1 from norm_e _, one_mul, le_refl]

-- The added 1 in the length budget absorbs rounding when n is odd.
private lemma stretch {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 16) (k : ℕ) (b : ℝ) (n : ℕ)
    (han : a * n ≤ (2^k + 1) / 16) :
    ‖∑ j ∈ Finset.range n, q a b j‖ ≤ 2^k * 26 / Real.sqrt a := by
  induction k generalizing b n with
  | zero =>
    rw [pow_zero, one_mul]
    apply short b n ha (by linarith)
    norm_num at han ⊢
    linarith
  | succ k ih =>
    let m := n / 2
    let r := n - m
    have hm : 2 * m ≤ n + 1 := by unfold m; omega
    have hr : 2 * r ≤ n + 1 := by unfold r m; omega
    have heq : n = m + r := by unfold r m; omega
    have aux (j : ℕ) (hj : 2*j ≤ n+1) : a * j ≤ (2^k + 1) / 16 := by
      have hj' : 2 * (j:ℝ) ≤ (n:ℝ) + 1 := by exact_mod_cast hj
      rw [pow_succ] at han
      linarith [mul_le_mul_of_nonneg_left hj' ha.le]
    rw [heq]
    refine (split_sum a b m r).trans ?_
    rw [show (2:ℝ)^(k+1) * 26 / Real.sqrt a =
        2^k * 26 / Real.sqrt a + 2^k * 26 / Real.sqrt a by ring]
    exact add_le_add (ih _ _ (aux m hm)) (ih _ _ (aux r hr))

private lemma bound_pos {a : ℝ} (b : ℝ) (n : ℕ) (ha : 0 < a) (han : a * n ≤ 1) :
    ‖∑ j ∈ Finset.range n, q a b j‖ ≤ 416 / Real.sqrt a := by
  rcases le_or_gt a (1/16) with h | h
  · have hs := stretch ha h 4 b n (by norm_num; linarith)
    norm_num at hs
    exact hs
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hs : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr
    ((le_mul_of_one_le_right ha.le h1).trans han)
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖q a b j‖ := norm_sum_le _ _
    _ = (n:ℝ) := by simp [q, norm_e]
    _ ≤ 16 := by nlinarith
    _ ≤ 416 / Real.sqrt a := (le_div_iff₀ (Real.sqrt_pos.2 ha)).mpr (by linarith)

theorem bound : ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (n : ℕ), a ≠ 0 → |a| * (n:ℝ) ≤ 1 →
    ‖∑ j ∈ Finset.range n, Complex.exp
      (Complex.I * (2 * Real.pi * (a * (j:ℝ)^2 + b * (j:ℝ)) : ℝ))‖ ≤ C / Real.sqrt |a| := by
  refine ⟨416, by norm_num, ?_⟩
  intro a b n ha han
  change ‖∑ j ∈ Finset.range n, q a b j‖ ≤ 416 / Real.sqrt |a|
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at han ⊢
    have he : (∑ j ∈ Finset.range n, q (-a) (-b) j) =
        starRingEnd ℂ (∑ j ∈ Finset.range n, q a b j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold q
      rw [← e_conj]
      congr 1
      ring
    have hs := bound_pos (-b) n (neg_pos.mpr h) han
    rw [he, Complex.norm_conj] at hs
    exact hs
  · rw [abs_of_pos h] at han ⊢
    exact bound_pos b n h han

end
end BvShort
end

section
namespace BvBucket

/-- Some consecutive gap is at most twice the diameter divided by the cardinality. -/
private theorem smallGap (S : Finset ℤ) (hd : 4 ≤ S.card) :
    ∃ s ∈ S, ∃ t ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      s < t ∧ y < z ∧ ((z : ℝ) - y) * S.card ≤ 2 * ((t : ℝ) - s) := by
  let f : ℕ → ℤ := fun i =>
    if hi : i < S.card then S.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  have mem (i : ℕ) (hi : i < S.card) : f i ∈ S := by
    dsimp only [f]
    rw [dite_eq_left hi]
    exact S.orderEmbOfFin_mem rfl _
  have inc {i j : ℕ} (hij : i < j) (hj : j < S.card) : f i < f j := by
    dsimp only [f]
    rw [dite_eq_left (lt_trans hij hj), dite_eq_left hj]
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  let n := S.card - 1
  have hn : n < S.card := by dsimp [n]; omega
  have hn0 : 0 < n := by dsimp [n]; omega
  have hfst := inc hn0 hn
  have span : 0 < (f n : ℝ) - f 0 := sub_pos.mpr (by exact_mod_cast hfst)
  have hex : ∃ i < n, ((f (i+1) : ℝ) - f i) * S.card ≤
      2 * ((f n : ℝ) - f 0) := by
    by_contra! hall
    have aux (i : ℕ) (hi : i ≤ n) :
        2 * ((f n : ℝ) - f 0) * i ≤ ((f i : ℝ) - f 0) * S.card := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := hall i hi
        have h2 := ih (Nat.le_of_succ_le hi)
        rw [Nat.cast_succ]
        linarith only [h1, h2]
    have hlen : (S.card : ℝ) < 2 * n := by
      exact_mod_cast (show S.card < 2 * n by dsimp [n]; omega)
    have hlt := mul_lt_mul_of_pos_left hlen span
    linarith only [hlt, aux n le_rfl]
  obtain ⟨i, hi, hgap⟩ := hex
  have hnext : i + 1 < S.card := lt_of_le_of_lt hi hn
  exact ⟨f 0, mem 0 (by omega), f n, mem n hn, f i, mem i (lt_trans hi hn),
    f (i+1), mem _ hnext, hfst, inc (Nat.lt_succ_self i) hnext, hgap⟩

/-- The determinant of two approximations lies strictly between -1 and 1. -/
private theorem align (a N : ℝ) (hN : 0 < N) (J q m p : ℤ)
    (hJ : 0 < (J : ℝ)) (hq : 0 < (q : ℝ))
    (hJN : (J : ℝ) ≤ 2 * N) (hqN : (q : ℝ) ≤ 2 * N)
    (hm : |2 * a * (J : ℝ) - m| ≤ 1 / (8 * N))
    (hp : |2 * a * (q : ℝ) - p| ≤ 1 / (8 * N)) :
    (J : ℝ) * |2 * a * (q : ℝ) - p| = (q : ℝ) * |2 * a * (J : ℝ) - m| := by
  have bound {x e : ℝ} (hx : 0 < x) (hxN : x ≤ 2 * N)
      (he : |e| ≤ 1 / (8 * N)) : |x * e| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hx]
    calc
      _ ≤ (2 * N) * (1 / (8 * N)) :=
        mul_le_mul hxN he (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp; norm_num
  have hdet : ((q * m - J * p : ℤ) : ℝ) =
      (J : ℝ) * (2 * a * q - p) - (q : ℝ) * (2 * a * J - m) := by
    push_cast
    ring
  have he : |((q * m - J * p : ℤ) : ℝ)| < 1 := by
    rw [hdet]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    linarith only [bound hJ hJN hp, bound hq hqN hm]
  have he' : |q * m - J * p| < (1 : ℤ) := by exact_mod_cast he
  have hz : q * m - J * p = 0 := by
    have := abs_lt.mp he'
    omega
  rw [hz, Int.cast_zero] at hdet
  have habs := congrArg abs (sub_eq_zero.mp hdet.symm)
  rw [abs_mul, abs_mul, abs_of_pos hJ, abs_of_pos hq] at habs
  exact habs

theorem close (a : ℝ) (N : ℕ) (hN : 0 < N) (S : Finset ℤ)
    (hS : S ⊆ Finset.Icc (-(N:ℤ)) N) (hd : 4 ≤ S.card)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ m : ℤ,
      |2 * a * ((x:ℝ) - (y:ℝ)) - (m:ℝ)| ≤ 1 / (8 * (N:ℝ))) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ (q:ℝ) * (S.card:ℝ) ≤ 4 * (N:ℝ) ∧
      |2 * a * (q:ℝ) - (p:ℝ)| * (N:ℝ) * (S.card:ℝ) ≤ 1 := by
  obtain ⟨s, hs, t, ht, y, hy, z, hz, hst, hyz, hgap⟩ := smallGap S hd
  obtain ⟨m, hm⟩ := h t ht s hs
  obtain ⟨p, hp⟩ := h z hz y hy
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ub {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) :
      ((x - y : ℤ) : ℝ) ≤ 2 * N := by
    have hx' := (Finset.mem_Icc.mp (hS hx)).2
    have hy' := (Finset.mem_Icc.mp (hS hy)).1
    exact_mod_cast (show x - y ≤ 2 * (N : ℤ) by omega)
  have hJ : 0 < ((t - s : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hst
  have hq : 0 < ((z - y : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hyz
  rw [← Int.cast_sub] at hm hp
  rw [← Int.cast_sub, ← Int.cast_sub] at hgap
  have hcol := align a N hNr (t-s) (z-y) m p hJ hq (ub ht hs) (ub hz hy) hm hp
  refine ⟨(z-y).toNat, p, by omega, ?_⟩
  have hcast : ((z-y).toNat : ℝ) = ((z-y : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hyz.le)]
  rw [hcast]
  refine ⟨by linarith only [hgap, ub ht hs], ?_⟩
  have hmN : |2 * a * ((t-s : ℤ) : ℝ) - m| * N ≤ 1 / 8 := by
    linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 8 * N)).mp hm]
  apply le_of_mul_le_mul_left _ hJ
  calc
    _ = (((t-s : ℤ) : ℝ) * |2 * a * ((z-y : ℤ) : ℝ) - p|) * N * S.card := by ring
    _ = (((z-y : ℤ) : ℝ) * S.card) * (|2 * a * ((t-s : ℤ) : ℝ) - m| * N) := by
      rw [hcol]
      ring
    _ ≤ (2 * ((t-s : ℤ) : ℝ)) * (1 / 8) :=
      mul_le_mul hgap hmN (by positivity) (by positivity)
    _ ≤ _ := by linarith only [hJ]

end BvBucket
end

section
namespace BvMax

open Finset

def seg (f : ℕ → ℂ) (i n : ℕ) := ∑ j ∈ Finset.range n, f (i+j)

private theorem seg_add (f : ℕ → ℂ) (i m n : ℕ) :
    seg f i (m+n) = seg f i m + seg f (i+m) n := by
  simp [seg, Finset.sum_range_add, Nat.add_assoc]

private theorem seg_le (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (i n : ℕ) :
    ‖seg f i n‖ ≤ (n:ℝ) := by
  unfold seg
  exact (norm_sum_le _ _).trans_eq (by simp [hf])

/-- Trim both ends of an extremal sum, then average the translates. -/
private theorem rectangle (f : ℕ → ℂ) (i N H A : ℕ) (D : ℝ)
    (hA : A + 2 * H = N) (hD : ‖seg f i N‖ = D)
    (hedge : ∀ k n : ℕ, k+n ≤ i+N → n ≤ 2*H → ‖seg f k n‖ ≤ D / 4) :
    (H : ℝ) * D / 2 ≤ ‖∑ v ∈ range H, seg f (i+v) A‖ := by
  have hv : ∀ v ∈ range H, ‖seg f i N - seg f (i+v) A‖ ≤ D / 2 := by
    intro v hv
    have hlt := mem_range.mp hv
    let w := N - (v + A)
    have hw : v + A + w = N := by unfold w; omega
    have hsplit : seg f i N - seg f (i+v) A = seg f i v + seg f (i+(v+A)) w := by
      rw [← hw, seg_add, seg_add]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (by
      linarith only [hedge i v (by omega) (by omega),
        hedge (i+(v+A)) w (by omega) (by omega)])
  have hsum : ‖∑ v ∈ range H, (seg f i N - seg f (i+v) A)‖ ≤
      (H : ℝ) * (D / 2) := by
    exact (norm_sum_le _ _).trans ((sum_le_sum hv).trans_eq (by simp))
  rw [sum_sub_distrib, sum_const, card_range] at hsum
  have h := (norm_sub_norm_le _ _).trans hsum
  rw [nsmul_eq_mul, Complex.norm_mul, Complex.norm_natCast, hD] at h
  linarith only [h]

/-- Maximize only over long windows; all shorter sums have a separate bound. -/
private theorem maximal (f : ℕ → ℂ) (M : ℕ) (a : ℝ)
    (hM : 1 / 16 < a * (M : ℝ)) :
    ∃ (B : ℝ) (i N : ℕ), 0 ≤ B ∧ i + N ≤ M ∧ 1 / 16 < a * (N:ℝ) ∧
      ‖seg f i N‖ = B * Real.sqrt N ∧
      ∀ k n : ℕ, k+n ≤ M → 1 / 16 < a * (n:ℝ) → ‖seg f k n‖ ≤ B * Real.sqrt n := by
  classical
  let W := ((range (M+1)) ×ˢ (range (M+1))).filter
    (fun p => p.1 + p.2 ≤ M ∧ 1/16 < a * (p.2:ℝ))
  have hw (k n : ℕ) (hk : k+n ≤ M) (hn : 1/16 < a * (n:ℝ)) : (k,n) ∈ W := by
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (show k < M+1 by omega), mem_range.mpr (show n < M+1 by omega)⟩, hk, hn⟩
  let ratio := fun p : ℕ × ℕ => ‖seg f p.1 p.2‖ / Real.sqrt p.2
  obtain ⟨⟨i,N⟩, hi, hmax⟩ := exists_max_image W ratio ⟨(0,M), hw 0 M (by omega) hM⟩
  obtain ⟨-, hin, hlong⟩ := mem_filter.mp hi
  change 1/16 < a * (N:ℝ) at hlong
  have hs (n : ℕ) (hn : 1/16 < a * (n:ℝ)) : 0 < Real.sqrt n := by
    have h : n ≠ 0 := by intro he; norm_num [he] at hn
    positivity
  refine ⟨ratio (i,N), i, N, div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _),
    hin, hlong, (div_mul_cancel₀ _ (hs N hlong).ne').symm, ?_⟩
  intro k n hk hn
  exact (div_le_iff₀ (hs n hn)).mp (hmax (k,n) (hw k n hk hn))

theorem window (f : ℕ → ℂ) (M : ℕ) (a K : ℝ)
    (hM : 1 / 16 < a * (M : ℝ)) (ha : 0 < a) (hK : 10000000000 ≤ K)
    (hf : ∀ j, ‖f j‖ = 1)
    (hshort : ∀ i n : ℕ, a * (n:ℝ) ≤ 1/16 → ‖seg f i n‖ ≤ K / Real.sqrt a) :
    ∃ B : ℝ, 0 ≤ B ∧ ‖seg f 0 M‖ ≤ B * Real.sqrt M ∧
      (B ≤ 10000 * K ∨ ∃ i N H A : ℕ, i + N ≤ M ∧ A + 2*H = N ∧
        0 < H ∧ N ≤ 128 * H ∧ 1/16 < a * (N:ℝ) ∧
        (∀ k n : ℕ, k+n ≤ M → n ≤ N → ‖seg f k n‖ ≤ B * Real.sqrt N) ∧
        (H:ℝ) * (B * Real.sqrt N) / 2 ≤ ‖∑ v ∈ range H, seg f (i+v) A‖) := by
  obtain ⟨B, i, N, hB, hi, hN, heq, hmax⟩ := maximal f M a hM
  refine ⟨B, hB, hmax 0 M (by omega) hM, ?_⟩
  by_cases hsmall : B ≤ 10000 * K
  · exact Or.inl hsmall
  have hBK := lt_of_not_ge hsmall
  have hn0 : N ≠ 0 := by intro he; norm_num [he] at hN
  have hs : 0 < Real.sqrt (N:ℝ) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ (N:ℝ) by positivity)
  have hlarge : 64 ≤ N := by
    have hb : B ≤ Real.sqrt N := by
      apply le_of_mul_le_mul_right _ hs
      rw [← heq, Real.mul_self_sqrt (by positivity)]
      exact seg_le f hf i N
    have ht : (8:ℝ) ≤ Real.sqrt N := by linarith only [hBK, hK, hb]
    have hNr : (64:ℝ) ≤ N := by nlinarith only [ht, hsq]
    exact_mod_cast hNr
  have hbase : K / Real.sqrt a ≤ B * Real.sqrt N / 4 := by
    have hroot : (1:ℝ) / 4 ≤ Real.sqrt a * Real.sqrt N := by
      have he : (Real.sqrt a * Real.sqrt N)^2 = a * (N:ℝ) := by
        rw [mul_pow, Real.sq_sqrt ha.le, hsq]
      have hn : 0 ≤ Real.sqrt a * Real.sqrt N := by positivity
      nlinarith only [he, hN, hn]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ha)]
    linarith only [mul_le_mul_of_nonneg_left hroot hB, hBK, hK]
  have hall (k n : ℕ) (hk : k+n ≤ M) :
      ‖seg f k n‖ ≤ max (B * Real.sqrt n) (B * Real.sqrt N / 4) := by
    rcases le_or_gt (a * (n:ℝ)) (1/16) with hn | hn
    · exact le_max_of_le_right ((hshort k n hn).trans hbase)
    · exact le_max_of_le_left (hmax k n hk hn)
  let H := N / 64
  let A := N - 2*H
  have hA : A + 2*H = N := by unfold A H; omega
  refine Or.inr ⟨i, N, H, A, hi, hA, by unfold H; omega, by unfold H; omega, hN, ?_, ?_⟩
  · intro k n hk hn
    refine (hall k n hk).trans (max_le ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hn)) hB
    · linarith only [mul_nonneg hB hs.le]
  · apply rectangle f i N H A _ hA heq
    intro k n hk hn
    refine (hall k n (hk.trans hi)).trans (max_le ?_ le_rfl)
    have hn' : (16:ℝ) * (n:ℝ) ≤ N := by
      exact_mod_cast (show 16*n ≤ N by unfold H at hn; omega)
    have hroot : 4 * Real.sqrt n ≤ Real.sqrt N := by
      nlinarith only [hn', hs, hsq, Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hroot hB]

end BvMax
end

namespace BvUpper
noncomputable section
open Finset
open scoped ComplexConjugate

/- The normalized character, and estimates by the distance to an integer. -/
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

lemma e_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, mul_add]

lemma e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) := by
  unfold e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

lemma e_int (m : ℤ) : e (m:ℝ) = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

lemma e_up (x : ℝ) : ‖e x - 1‖ ≤ 8 * |x| := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg x)

def rho (x : ℝ) := x - (⌊x+1/2⌋ : ℝ)

lemma rho_bounds (x : ℝ) : |rho x| ≤ 1/2 := by
  unfold rho
  have h := Int.floor_le (x+1/2)
  have k := Int.lt_floor_add_one (x+1/2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma e_low (x : ℝ) : 4 * |rho x| ≤ ‖e x - 1‖ := by
  have ew : e x = e (rho x) := by simp [rho,e_sub,e_int]
  rw [ew, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * rho x / 2 = Real.pi * rho x by ring,
    abs_mul, Nat.abs_ofNat]
  have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |rho x|)
    (by nlinarith [Real.pi_pos, rho_bounds x])
  rw [show 2 / Real.pi * (Real.pi * |rho x|) = 2 * |rho x| by
    field_simp] at h
  have h' : |Real.sin (Real.pi * |rho x|)| = |Real.sin (Real.pi * rho x)| := by
    rcases le_total 0 (rho x) with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, mul_neg, Real.sin_neg, abs_neg]
  rw [← h']
  linarith [le_abs_self (Real.sin (Real.pi * |rho x|))]

def dir (N : ℕ) : Finset ℤ := Icc (-(N:ℤ)) N
def meetSeg (A : ℕ) (h : ℤ) : Finset ℕ :=
  Ico (-h).toNat (min (A:ℤ) ((A:ℤ) - h)).toNat

lemma mem_seg {A : ℕ} {h : ℤ} {x : ℕ} :
    x ∈ meetSeg A h ↔ x < A ∧ 0 ≤ (x:ℤ) + h ∧ (x:ℤ) + h < A := by
  simp only [meetSeg, mem_Ico]
  omega

lemma sum_diff (A : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ u ∈ range A, ∑ x ∈ range A, f u x) =
      ∑ h ∈ dir A, ∑ x ∈ meetSeg A h, f ((x:ℤ)+h).toNat x := by
  rw [← sum_product', sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij' (fun p _ => ⟨(p.1:ℤ) - (p.2:ℤ), p.2⟩)
    (fun z _ => (((z.2:ℤ)+z.1).toNat, z.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u,x⟩ hs
    simp only [mem_product, mem_range] at hs
    simp only [mem_sigma, dir, mem_Icc, mem_seg]
    omega
  · rintro ⟨h,x⟩ ht
    simp only [mem_sigma, mem_seg] at ht
    simp only [mem_product, mem_range]
    omega
  · rintro ⟨u,x⟩ _
    simp
  · rintro ⟨h,x⟩ ht
    simp only [mem_sigma, mem_seg] at ht
    have : (((x:ℤ)+h).toNat:ℤ) - x = h := by omega
    simp only [this]
  · rintro ⟨u,x⟩ _
    simp

lemma e_tel (x : ℝ) (l n : ℕ) :
    (∑ j ∈ range n, e (x * ((l+j:ℕ):ℝ))) * (e x - 1) =
      e (x * ((l+n:ℕ):ℝ)) - e (x * (l:ℝ)) := by
  rw [sum_mul]
  have h (j : ℕ) : e (x * ((l+j:ℕ):ℝ)) * (e x - 1) =
      e (x * ((l+(j+1):ℕ):ℝ)) - e (x * ((l+j:ℕ):ℝ)) := by
    rw [mul_sub, mul_one, ← e_add]
    push_cast
    ring_nf
  simp_rw [h]
  simpa using sum_range_sub (fun j : ℕ => e (x * ((l+j:ℕ):ℝ))) n

def tag (N : ℕ) (x : ℝ) : ℕ := ⌊8 * (N:ℝ) * |rho x|⌋₊
def wt (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

lemma geo (x : ℝ) {A N : ℕ} (hAN : A ≤ N) (h : ℤ) :
    ‖∑ j ∈ meetSeg A h, e (x * j)‖ ≤ 8 * N * wt (tag N x) := by
  unfold meetSeg
  rw [sum_Ico_eq_sum_range]
  generalize (-h).toNat = l
  have H : (min (A:ℤ) ((A:ℤ)-h)).toNat - l ≤ N := by omega
  generalize (min (A:ℤ) ((A:ℤ)-h)).toNat - l = n at *
  let Z := ∑ j ∈ range n, e (x * ((l+j:ℕ):ℝ))
  have hu : ‖Z‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    simpa [e_norm] using (Nat.cast_le.mpr H : (n:ℝ) ≤ N)
  have hv : ‖Z‖ * ‖e x - 1‖ ≤ 2 := by
    rw [← norm_mul]
    unfold Z
    rw [e_tel]
    exact (norm_sub_le _ _).trans (by simp [e_norm]; norm_num)
  have ht : (tag N x : ℝ) ≤ 8 * (N:ℝ) * |rho x| := Nat.floor_le (by positivity)
  have he := e_low x
  have hk : (tag N x : ℝ) ≤ 2 * N * ‖e x - 1‖ :=
    ht.trans (by nlinarith [(show 0 ≤ (N:ℝ) by positivity)])
  unfold wt
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  change ‖Z‖ * _ ≤ _
  have hp := mul_le_mul_of_nonneg_left hk (norm_nonneg Z)
  nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ (N:ℝ) by positivity)]

/- Two independent differences, taken before taking absolute values. -/
def quad (a b : ℝ) (x : ℕ) : ℂ := e (a * (x:ℝ)^2 + b * (x:ℝ))
def rect (a b : ℝ) (i H A : ℕ) : ℂ :=
  ∑ v ∈ range H, ∑ u ∈ range A, quad a b (i+v+u)

lemma rect_diff (a b : ℝ) (i H A : ℕ) :
    rect a b i H A * conj (rect a b i H A) =
      ∑ h ∈ dir H, ∑ k ∈ dir A, ∑ x ∈ meetSeg H h, ∑ y ∈ meetSeg A k,
        quad a b (i+((x:ℤ)+h).toNat+((y:ℤ)+k).toNat) * conj (quad a b (i+x+y)) := by
  unfold rect
  rw [map_sum, sum_mul_sum, sum_diff]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm (s := dir A)]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum, sum_mul_sum, sum_diff]

lemma shift_cast (x : ℕ) (h : ℤ) (hx : 0 ≤ (x:ℤ)+h) :
    (((x:ℤ)+h).toNat : ℝ) = (x:ℝ)+(h:ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hx

lemma factored (a b : ℝ) (i H A : ℕ) (h k : ℤ) :
    (∑ x ∈ meetSeg H h, ∑ y ∈ meetSeg A k,
      quad a b (i+((x:ℤ)+h).toNat+((y:ℤ)+k).toNat) * conj (quad a b (i+x+y))) =
    e (a * ((h+k:ℤ):ℝ)^2 + (2*a*i+b)*((h+k:ℤ):ℝ)) *
      ((∑ x ∈ meetSeg H h, e (2*a*((h+k:ℤ):ℝ)*x)) *
       (∑ y ∈ meetSeg A k, e (2*a*((h+k:ℤ):ℝ)*y))) := by
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [quad, quad, ← e_sub, ← e_add, ← e_add]
  congr 1
  simp only [Nat.cast_add, shift_cast x h (mem_seg.mp hx).2.1,
    shift_cast y k (mem_seg.mp hy).2.1, Int.cast_add]
  ring

lemma along_diff {A H N : ℕ} (hap : A+H ≤ N) (hp : 0 < N)
    (w : ℤ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ h ∈ dir H, ∑ k ∈ dir A, w (h+k)) ≤ 3 * N * ∑ t ∈ dir N, w t := by
  have hc : ((dir H).card:ℝ) ≤ 3 * N := by
    have hj : (dir H).card ≤ 3*N := by rw [dir, Int.card_Icc]; omega
    exact_mod_cast hj
  calc
    _ ≤ ∑ _h ∈ dir H, ∑ t ∈ dir N, w t := by
      refine sum_le_sum fun h hh => ?_
      rw [← sum_image (f := w) (g := fun k : ℤ => h+k)
        (by intro x _ y _ he; exact add_left_cancel he)]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => hw t)
      intro t ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      simp only [dir,mem_Icc] at hh hk ⊢
      omega
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun t _ => hw t)

lemma rect_bound (a b : ℝ) (i H A N : ℕ) (h : A+H ≤ N) (hn : 0 < N) :
    ‖rect a b i H A‖^2 ≤ 192 * (N:ℝ)^3 *
      (∑ t ∈ dir N, (wt (tag N (2*a*t)))^2) := by
  let w (t : ℤ) := (wt (tag N (2*a*t)))^2
  have hh := along_diff h hn w (fun _ => sq_nonneg _)
  have hnorm : ‖rect a b i H A‖^2 = ‖rect a b i H A * conj (rect a b i H A)‖ := by
    simp [sq]
  rw [hnorm, rect_diff]
  calc
    _ ≤ ∑ h ∈ dir H, ∑ k ∈ dir A, (8*(N:ℝ))^2 * w (h+k) := by
      refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => ?_
      rw [factored, norm_mul, e_norm, one_mul, norm_mul]
      have gg := geo (2*a*((j+k:ℤ):ℝ)) (A:=H) (N:=N) (by omega) j
      have gf := geo (2*a*((j+k:ℤ):ℝ)) (A:=A) (N:=N) (by omega) k
      rw [show w (j+k) = (wt (tag N (2*a*((j+k:ℤ):ℝ))))^2 from rfl, ← mul_pow, sq]
      exact mul_le_mul gg gf (norm_nonneg _) ((norm_nonneg _).trans gg)
    _ ≤ _ := by
      simp_rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (8*(N:ℝ)))).trans_eq (by
        change _ = 192 * (N:ℝ)^3 * ∑ t ∈ dir N, w t
        ring)

lemma compare_rectangle (B : ℝ) (H N : ℕ) (hN : 0 < N) (hB : 0 ≤ B)
    (hs : N ≤ 128 * H) (D R : ℝ) (hd : 0 ≤ D)
    (hr : (H:ℝ) * (B * Real.sqrt N) / 2 ≤ R)
    (hu : R^2 ≤ 192 * (N:ℝ)^3 * (4 * D)) :
    B^2 ≤ 100000000 * D := by
  have hg : (N:ℝ) ≤ 128 * H := by exact_mod_cast hs
  have hn : 0 < (N:ℝ) := by positivity
  have hx : (N:ℝ) * (B * Real.sqrt N) / 256 ≤ R := by
    linarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ B * Real.sqrt N by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) hx 2
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn.le] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^3 by positivity)
  linarith only [hh,hu,mul_nonneg (pow_nonneg hn.le 3) hd]

lemma large_window (a b B : ℝ) (d r M i N H A : ℕ)
    (hd : 1 ≤ d) (hr : r ≤ d)
    (hb : b * d = (2 * (r:ℝ) + 1 / Real.sqrt 2) * a)
    (hB : 10000000000 ≤ B) (hi : i + N ≤ M) (he : A + 2 * H = N)
    (hh : 0 < H) (hn : N ≤ 128 * H) (ha : 1/16 < |a| * N)
    (hseg : ∀ k n : ℕ, k+n ≤ M → n ≤ N →
      ‖BvMax.seg (quad a b) k n‖ ≤ B * Real.sqrt N)
    (hrect : (H:ℝ) * (B * Real.sqrt N) / 2 ≤ ‖rect a b i H A‖) :
    B^4 ≤ 10^26 * d * |a| * M := by
  have hN : 0 < N := by omega
  have hBp : 0 < B := by linarith
  obtain ⟨S,hS,hc,hw⟩ := BvMass.bound a N hN
  have hz : ‖rect a b i H A‖^2 ≤ 192 * (N:ℝ)^3 * (4 * (S.card:ℝ)) :=
    (rect_bound a b i H A N (by omega) hN).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have hsq := compare_rectangle B H N hN hBp.le hn _ _ (by positivity) hrect hz
  have hD : 10000 ≤ (S.card:ℝ) := by nlinarith only [hsq,hB]
  obtain ⟨q,p,hq,hQ,hP⟩ := BvBucket.close a N hN S hS
    (by exact_mod_cast (show (4:ℝ) ≤ S.card by linarith)) hc
  obtain ⟨m,hT⟩ := BvSync.bound a b (B * Real.sqrt N) (S.card:ℝ) M i N H A q p
    (by positivity) hD hi he hh hn hq hQ hP hseg hrect
  have hv := BvDioph.bound d r M N q p m a b (S.card:ℝ)
    hd hr hN (by omega) hq ha hb hD hQ hP hT
  have hf := pow_le_pow_left₀ (sq_nonneg B) hsq 2
  linarith only [hv,hf]

lemma seg_norm (a b : ℝ) (i n : ℕ) :
    ‖BvMax.seg (quad a b) i n‖ =
      ‖∑ j ∈ range n, quad a (2*a*i+b) j‖ := by
  have he : BvMax.seg (quad a b) i n = e (a*i^2+b*i) *
      (∑ j ∈ range n, quad a (2*a*i+b) j) := by
    rw [BvMax.seg, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [quad,quad,← e_add]
    congr 1
    push_cast
    ring
  rw [he, norm_mul,e_norm,one_mul]

lemma window_result (a b K : ℝ) (d r M : ℕ)
    (hd : 1 ≤ d) (hr : r ≤ d)
    (hb : b * d = (2 * (r:ℝ) + 1 / Real.sqrt 2) * a)
    (ha : 0 < |a|) (hK : 10000000000 ≤ K)
    (hs : ∀ c : ℝ, ∀ n : ℕ, |a| * n ≤ 1 →
      ‖∑ j ∈ range n, quad a c j‖ ≤ K / Real.sqrt |a|)
    (hM : 1/16 < |a| * M) :
    ∃ B : ℝ, 0 ≤ B ∧ ‖∑ j ∈ range M, quad a b j‖ ≤ B * Real.sqrt M ∧
      B^4 ≤ (100000*K)^4 * d * |a| * M := by
  have hshort (i n : ℕ) (hn : |a| * n ≤ 1/16) :
      ‖BvMax.seg (quad a b) i n‖ ≤ K / Real.sqrt |a| := by
    rw [seg_norm]
    exact hs _ n (by linarith)
  obtain ⟨B,hB,hz,hsplit⟩ := BvMax.window (quad a b) M |a| K hM ha hK
    (fun j => e_norm _) hshort
  refine ⟨B,hB,by simpa only [BvMax.seg,zero_add] using hz,?_⟩
  by_cases hw : B ≤ 10000*K
  · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hl : 1/16 ≤ (d:ℝ) * (|a| * M) := hM.le.trans (le_mul_of_one_le_left (by positivity) hd')
    have hy := mul_le_mul_of_nonneg_left hl (show 0 ≤ (100000*K)^4 by positivity)
    have hh := pow_le_pow_left₀ hB hw 4
    linarith only [hy,hh,show 0 ≤ K^4 by positivity]
  obtain ⟨i,N,H,A,hi,he,hh,hn,ha',hseg,hrect⟩ := hsplit.resolve_left hw
  have hbig := large_window a b B d r M i N H A hd hr hb (by linarith) hi he hh hn ha' hseg hrect
  have hc : (10:ℝ)^26 ≤ (100000*K)^4 := by
    have lk : (10:ℝ)^7 ≤ 100000*K := by linarith
    exact (show (10:ℝ)^26 ≤ (10^7)^4 by norm_num).trans
      (pow_le_pow_left₀ (by positivity) lk 4)
  exact hbig.trans (by gcongr)

lemma scale_long (d M w K B : ℝ)
    (hd : 0 ≤ d) (hm : 0 < M) (hw : 0 ≤ w) (hk : 0 ≤ K)
    (hb : B^4 ≤ (100000*K)^4 * d * (Real.sqrt 2 * w * d^2) * M) :
    B * Real.sqrt M / M ≤ 1000000*K * ((d^3*w/M)^((1:ℝ)/4)) := by
  have hg : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hh : B^4 ≤ (1000000*K)^4 * d^3 * w * M :=
    hb.trans (calc
      _ ≤ (100000*K)^4 * d * (2 * w * d^2) * M := by gcongr
      _ ≤ _ := by
        linarith only [show 0 ≤ K^4*d^3*w*M by positivity])
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (show 0 ≤ d^3*w/M by positivity),
    show (1:ℝ)/4 * ((4:ℕ):ℝ) = 1 by norm_num, Real.rpow_one, div_pow, mul_pow,
    show (Real.sqrt M)^4 = M^2 by
      rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hm.le]]
  field_simp
  linarith only [hh]

lemma scale_short (d M w K : ℝ)
    (hd : 0 < d) (hm : 0 < M) (hw : 0 < w) (hk : 0 ≤ K) :
    K / Real.sqrt (Real.sqrt 2 * w * d^2) / M ≤
      1000000*K * (1 / (d*M*Real.sqrt w)) := by
  have hg : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have he : d * Real.sqrt w ≤ Real.sqrt (Real.sqrt 2 * w * d^2) := by
    calc
      _ = Real.sqrt (1 * w * d^2) := by
        rw [one_mul, Real.sqrt_mul hw.le, Real.sqrt_sq hd.le, mul_comm]
      _ ≤ _ := Real.sqrt_le_sqrt (by gcongr)
  calc
    _ ≤ K / (d * Real.sqrt w) / M := by gcongr
    _ = K * (1 / (d*M*Real.sqrt w)) := by field_simp
    _ ≤ _ := by gcongr; linarith

/- Return from the shifted quadratic polynomial to the prescribed sampling progression. -/
def obs (n : ℕ) := 2 * Real.pi * ((n:ℝ) + Real.sqrt 2 * (n:ℝ)^2)

lemma shifted (d r M : ℕ) (w : ℝ) :
    ‖∑ j ∈ range M, Complex.exp (Complex.I * (w*obs (d*j+r) : ℝ))‖ =
      ‖∑ j ∈ range M, quad (Real.sqrt 2 * w * d^2)
        (w*d + 2 * Real.sqrt 2 * w * d * r) j‖ := by
  have hk : (∑ j ∈ range M, Complex.exp (Complex.I * (w * obs (d*j+r) : ℝ))) =
      e (w * (r + Real.sqrt 2 * r^2)) *
        (∑ j ∈ range M, quad (Real.sqrt 2 * w * d^2)
          (w*d + 2 * Real.sqrt 2 * w * d * r) j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [quad, ← e_add]
    unfold obs e
    congr 3
    push_cast
    ring
  rw [hk, norm_mul,e_norm,one_mul]

theorem upper : ∃ C : ℝ, 0 < C ∧
    ∀ d r M : ℕ, 1 ≤ d → 1 ≤ r → r ≤ d → 1 ≤ M → ∀ w : ℝ, w ≠ 0 →
      ‖∑ j ∈ range M, Complex.exp (Complex.I * (w*obs (d*j+r) : ℝ))‖ / (M:ℝ) ≤
      C * ((((d:ℝ)^3*|w|)/M)^((1:ℝ)/4) + 1/((d:ℝ)*M*Real.sqrt |w|)) := by
  obtain ⟨c,hc,hbase⟩ := BvShort.bound
  let K := c + 10000000000
  have hK : 10000000000 ≤ K := by unfold K; linarith
  have hkp : 0 < K := by linarith
  refine ⟨1000000*K, by positivity, ?_⟩
  intro d r M hd _ hr hm w hw
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  have hm' : (0:ℝ) < M := by exact_mod_cast (show 0 < M from hm)
  have hw' := abs_pos.mpr hw
  let a : ℝ := Real.sqrt 2 * w * d^2
  let b : ℝ := w*d + 2 * Real.sqrt 2 * w * d * r
  have hbw : b * d = (2*(r:ℝ) + 1 / Real.sqrt 2) * a := by
    unfold a b
    field_simp
    ring
  have haw : |a| = Real.sqrt 2 * |w| * d^2 := by
    unfold a
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 2),abs_of_nonneg (sq_nonneg (d:ℝ))]
  have ha : 0 < |a| := by rw [haw]; positivity
  have hs (b' : ℝ) (n : ℕ) (hn : |a| * n ≤ 1) :
      ‖∑ j ∈ range n, quad a b' j‖ ≤ K / Real.sqrt |a| :=
    (hbase a b' n (abs_pos.mp ha) hn).trans
      (div_le_div_of_nonneg_right (by unfold K; linarith) (Real.sqrt_nonneg _))
  rw [shifted, mul_add]
  change ‖∑ j ∈ range M, quad a b j‖ / (M:ℝ) ≤ _
  by_cases hl : 1/16 < |a| * (M:ℝ)
  · obtain ⟨B,_,hz,hb⟩ := window_result a b K d r M hd hr hbw ha hK hs hl
    rw [haw] at hb
    exact (div_le_div_of_nonneg_right hz hm'.le).trans
      ((scale_long d M |w| K B hd'.le hm' hw'.le hkp.le hb).trans
        (le_add_of_nonneg_right (by positivity)))
  · have hz := hs b M (by linarith)
    rw [haw] at hz
    exact (div_le_div_of_nonneg_right hz hm'.le).trans
      ((scale_short d M |w| K hd' hm' hw' hkp.le).trans (le_add_of_nonneg_left (by positivity)))

end
end BvUpper


/- BV01. A finite proof by differencing a rectangle twice and using Pell approximants for sharpness. -/
theorem Conjectures.TriangleLogSaving.Bv01 : (open scoped Classical in
let a := fun n : ℕ => 2*Real.pi*((n:ℝ)+Real.sqrt 2 * (n:ℝ)^2)
let K := fun (d r M : ℕ) (w : ℝ) =>
 ‖∑ j ∈ Finset.range M, Complex.exp (Complex.I * (w*a (d*j+r) : ℝ))‖ / (M:ℝ)
∃ C c : ℝ, 0 < C ∧ 0 < c ∧
 (∀ d r M : ℕ, 1 ≤ d → 1 ≤ r → r ≤ d → 1 ≤ M → ∀ w : ℝ, w ≠ 0 →
  K d r M w ≤ C * ((((d:ℝ)^3*|w|)/M)^((1:ℝ)/4) +
   1/((d:ℝ)*M*Real.sqrt |w|))) ∧
 (∀ L : ℕ, ∃ M : ℕ, L < M ∧ ∃ w : ℝ, 1/4 ≤ w ∧ w ≤ 1/2 ∧
   c/(M:ℝ)^((1:ℝ)/4) ≤ K 1 1 M w)) := by
  obtain ⟨C,hC,hupper⟩ := BvUpper.upper
  obtain ⟨c,hc,hlower⟩ := BvLower.lower
  exact ⟨C,c,hC,hc,hupper,hlower⟩
