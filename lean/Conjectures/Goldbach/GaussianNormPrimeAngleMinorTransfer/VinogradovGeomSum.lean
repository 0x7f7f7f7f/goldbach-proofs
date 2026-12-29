import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Defs
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4A: Dirichlet Approximation, Geometric Sums, Vinogradov Lemma, Weyl Squaring & Divisor Bound

Provides the completely unconditional exponential-sum and arithmetic primitives for Stage 4:
1. `dirichlet_approx`: pigeonhole rational approximation `|α - a/q| ≤ 1/(q*Q)` with `1 ≤ q ≤ Q`, `gcd(a,q)=1`.
2. `distToInt`, `minGeom`, and `norm_geom_phase_sum_le`: geometric exponential sum bound via Jordan's inequality.
3. `vinogradov_minGeom_sum_le`: Vinogradov reciprocal-distance sum bound for `|α - a/q| ≤ 2/q^2`.
4. `norm_quad_phase_sum_sq_le`: Weyl squaring bound for `‖∑_{x=1}^M e(θ x^2)‖^2`.
5. `exists_gTau_rpow_bound`: pointwise Gaussian divisor bound `gTau z ≤ C_div * (gnorm z)^(1/200)`,
   yielding `gRepCount n ≤ C_div * n^(1/100)` and `gTau (n : ℤ[i]) ≤ C_div * n^(1/100)`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Complex GaussianChen

noncomputable section

/-! ### Part 1: Dirichlet's Approximation Theorem -/

/-- **Dirichlet's Approximation Theorem**: For any `α : ℝ` and `Q ≥ 1`, there exist `1 ≤ q ≤ Q`
and `a : ℤ` with `Int.gcd a q = 1` and `|α - a / q| ≤ 1 / (q * Q)`. -/
theorem dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let bucket : Fin (Q + 1) → Fin Q := fun j =>
    ⟨⌊(Q : ℝ) * Int.fract ((j.1 : ℝ) * α)⌋₊, by
      have hfr_lt : Int.fract ((j.1 : ℝ) * α) < 1 := Int.fract_lt_one _
      have hfr_nn : 0 ≤ Int.fract ((j.1 : ℝ) * α) := Int.fract_nonneg _
      have hmul : (Q : ℝ) * Int.fract ((j.1 : ℝ) * α) < (Q : ℝ) := by nlinarith
      exact Nat.floor_lt (by positivity) |>.mpr hmul⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- WLOG `i.1 < j.1`
  have hpair : ∃ i' j' : Fin (Q + 1), i'.1 < j'.1 ∧ bucket i' = bucket j' := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hbuck⟩
    · exact ⟨j, i, hgt, hbuck.symm⟩
  obtain ⟨i', j', hlt, hbeq⟩ := hpair
  set q₀ : ℕ := j'.1 - i'.1
  set a₀ : ℤ := ⌊(j'.1 : ℝ) * α⌋ - ⌊(i'.1 : ℝ) * α⌋
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ Q := by have := j'.2; omega
  have hfract_diff : |Int.fract ((j'.1 : ℝ) * α) - Int.fract ((i'.1 : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    have hfl_eq : ⌊(Q : ℝ) * Int.fract ((i'.1 : ℝ) * α)⌋₊ =
        ⌊(Q : ℝ) * Int.fract ((j'.1 : ℝ) * α)⌋₊ := congrArg Fin.val hbeq
    set k : ℕ := ⌊(Q : ℝ) * Int.fract ((i'.1 : ℝ) * α)⌋₊
    have hi1 : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((i'.1 : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
    have hi2 : (Q : ℝ) * Int.fract ((i'.1 : ℝ) * α) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj1 : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((j'.1 : ℝ) * α) := by
      rw [hfl_eq]; exact Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
    have hj2 : (Q : ℝ) * Int.fract ((j'.1 : ℝ) * α) < (k : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have hQdiff : |(Q : ℝ) * (Int.fract ((j'.1 : ℝ) * α) - Int.fract ((i'.1 : ℝ) * α))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hQ_pos] at hQdiff
    rw [le_div_iff₀ hQ_pos, mul_comm]
    exact hQdiff
  have hq₀α : |(q₀ : ℝ) * α - (a₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hsub : (q₀ : ℝ) * α - (a₀ : ℝ) =
        Int.fract ((j'.1 : ℝ) * α) - Int.fract ((i'.1 : ℝ) * α) := by
      dsimp only [q₀, a₀]
      rw [Nat.cast_sub hlt.le, Int.cast_sub, Int.fract, Int.fract]
      ring
    rw [hsub]
    exact hfract_diff
  -- Reduce `a₀ / q₀` to lowest terms
  set d : ℕ := Int.gcd a₀ q₀
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    have := Int.gcd_eq_zero_iff.mp h0
    omega
  have hd_dvd_q : d ∣ q₀ := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a₀ q₀)
  have hd_dvd_a : (d : ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ q₀
  set q : ℕ := q₀ / d
  set a : ℤ := a₀ / (d : ℤ)
  have hq_mul : q * d = q₀ := Nat.div_mul_cancel hd_dvd_q
  have ha_mul : a * (d : ℤ) = a₀ := Int.ediv_mul_cancel hd_dvd_a
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_q) hd_pos
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ d).trans hq₀_le
  have hcop : Int.gcd a q = 1 := by
    have h1 : Int.gcd (a * (d : ℤ)) ((q * d : ℕ) : ℤ) = d := by rw [ha_mul, hq_mul]
    have h2 : Int.gcd (a * (d : ℤ)) ((q * d : ℕ) : ℤ) = Int.gcd a q * d := by
      simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right]
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right hd_pos (by simpa using h1)
  have hrat_eq : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hq₀_eq : (q₀ : ℝ) = (q : ℝ) * (d : ℝ) := by exact_mod_cast hq_mul.symm
    have ha₀_eq : (a₀ : ℝ) = (a : ℝ) * (d : ℝ) := by exact_mod_cast ha_mul.symm
    rw [hq₀_eq, ha₀_eq]; field_simp [hd_ne, hq_ne]
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_le_q₀ : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ d
  refine ⟨q, a, hq_pos, hq_le, hcop, ?_⟩
  rw [hrat_eq]
  calc |α - (a₀ : ℝ) / (q₀ : ℝ)|
      = |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ) := by
        rw [show α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) by
          field_simp [hq₀_posR.ne'], abs_div, abs_of_pos hq₀_posR]
    _ ≤ (1 / (Q : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right hq₀α hq₀_posR.le
    _ = 1 / ((q₀ : ℝ) * (Q : ℝ)) := by rw [div_div, mul_comm (Q : ℝ)]
    _ ≤ 1 / ((q : ℝ) * (Q : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_right hq_le_q₀ hQ_pos.le)

/-! ### Part 2: Distance to nearest integer & geometric exponential sum bound -/

/-- Distance `‖θ‖` from `θ : ℝ` to the nearest integer. -/
def distToInt (θ : ℝ) : ℝ := |θ - round θ|

lemma distToInt_nonneg (θ : ℝ) : 0 ≤ distToInt θ := abs_nonneg _

lemma distToInt_le_half (θ : ℝ) : distToInt θ ≤ 1 / 2 := abs_sub_round θ

lemma distToInt_le_abs_sub_int (θ : ℝ) (m : ℤ) : distToInt θ ≤ |θ - (m : ℝ)| := by
  unfold distToInt
  by_cases h : round θ = m
  · rw [h]
  · have hdiff : (1 : ℝ) ≤ |(round θ : ℝ) - (m : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |round θ - m| := Int.one_le_abs (sub_ne_zero.mpr h)
      exact_mod_cast h1
    have hr := abs_sub_round θ
    have htri := abs_sub_abs_le_abs_sub ((round θ : ℝ) - (m : ℝ)) ((round θ : ℝ) - θ)
    have hrew : ((round θ : ℝ) - (m : ℝ)) - ((round θ : ℝ) - θ) = θ - (m : ℝ) := by ring
    rw [hrew, abs_sub_comm (round θ : ℝ) θ] at htri
    linarith

lemma distToInt_add_int (θ : ℝ) (m : ℤ) : distToInt (θ + (m : ℝ)) = distToInt θ := by
  unfold distToInt
  rw [round_add_intCast, Int.cast_add]
  ring_nf

lemma distToInt_sub_int (θ : ℝ) (m : ℤ) : distToInt (θ - (m : ℝ)) = distToInt θ := by
  simpa [sub_eq_add_neg] using distToInt_add_int θ (-m)

/-- Safe cutoff `min(M, 1 / (2 ‖θ‖))` that equals `M` (not `0`) when `‖θ‖ = 0`. -/
def minGeom (M θ : ℝ) : ℝ :=
  if distToInt θ = 0 then M else min M (1 / (2 * distToInt θ))

lemma minGeom_nonneg {M : ℝ} (hM : 0 ≤ M) (θ : ℝ) : 0 ≤ minGeom M θ := by
  unfold minGeom
  split_ifs
  · exact hM
  · exact le_min hM (div_nonneg zero_le_one (mul_nonneg (by norm_num) (distToInt_nonneg θ)))

lemma minGeom_le_left (M θ : ℝ) : minGeom M θ ≤ M := by
  unfold minGeom
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma minGeom_le_right {M θ : ℝ} (hpos : 0 < distToInt θ) :
    minGeom M θ ≤ 1 / (2 * distToInt θ) := by
  unfold minGeom
  rw [ite_eq_right hpos.ne']
  exact min_le_right _ _

lemma minGeom_mono_left {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (θ : ℝ) : minGeom M₁ θ ≤ minGeom M₂ θ := by
  unfold minGeom
  split_ifs
  · exact hM
  · exact min_le_min_right _ hM

/-- Jordan lower bound `4 * distToInt θ ≤ ‖e(θ) - 1‖`. -/
lemma four_mul_distToInt_le_norm_exp_sub_one (θ : ℝ) :
    4 * distToInt θ ≤ ‖Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) - 1‖ := by
  set r0 : ℤ := round θ
  set t : ℝ := θ - (r0 : ℝ)
  have ht_abs : |t| = distToInt θ := rfl
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round θ
  have hexp_eq : Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨r0, ?_⟩
    have hθ : θ = t + (r0 : ℝ) := by dsimp only [t]; ring
    rw [hθ]; push_cast; ring
  rw [hexp_eq]
  have hnorm_sin : ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖ =
      2 * |Real.sin (Real.pi * t)| := by
    have hsq : ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
        (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
        have h1 := Real.cos_two_mul (Real.pi * t)
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
        rw [show 2 * (Real.pi * t) = 2 * Real.pi * t by ring] at h1
        linarith
      have hsc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [mul_pow, sq_abs]
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hnorm_sin]
  have hpi_t_nn : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
  have hpi_t_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hjordan : (2 / Real.pi) * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin hpi_t_nn hpi_t_le
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg ht0]))]
    · have hneg : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (-t)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [abs_of_nonpos ht0, hneg, abs_neg]
      have h1 : 0 ≤ Real.pi * (-t) := by nlinarith [Real.pi_pos]
      have h2 : Real.pi * (-t) ≤ Real.pi := by
        have : -t ≤ 1 / 2 := by rwa [abs_of_nonpos ht0] at ht_le
        nlinarith [Real.pi_pos]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)]
  rw [hsin_abs, ← ht_abs]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsimp : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by field_simp [hpi_ne]
  linarith

/-- Geometric exponential sum bound over any integer interval `[A, B]`. -/
theorem norm_geom_phase_sum_le (θ : ℝ) (A B : ℕ) {M : ℝ}
    (hcard : ((Finset.Icc A B).card : ℝ) ≤ M) :
    ‖∑ n ∈ Finset.Icc A B, phase θ n‖ ≤ minGeom M θ := by
  have htriv : ‖∑ n ∈ Finset.Icc A B, phase θ n‖ ≤ M := by
    calc ‖∑ n ∈ Finset.Icc A B, phase θ n‖
        ≤ ∑ n ∈ Finset.Icc A B, ‖phase θ n‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc A B, (1 : ℝ) := Finset.sum_congr rfl fun n _ => norm_phase θ n
      _ = ((Finset.Icc A B).card : ℝ) := by simp
      _ ≤ M := hcard
  unfold minGeom
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    by_cases hAB : A ≤ B
    · set z : ℂ := Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hphase_pow : ∀ n : ℕ, phase θ n = z ^ n := by
        intro n
        unfold phase
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have htele : (z - 1) * (∑ n ∈ Finset.Icc A B, phase θ n) = z ^ (B + 1) - z ^ A := by
        simp_rw [hphase_pow]
        have h1 : (z - 1) * (∑ n ∈ Finset.Icc A B, z ^ n) =
            (∑ n ∈ Finset.Icc A B, z ^ (n + 1)) - (∑ n ∈ Finset.Icc A B, z ^ n) := by
          rw [sub_mul, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun n _ => by rw [pow_succ']
        rw [h1]
        have hshift : (∑ n ∈ Finset.Icc A B, z ^ (n + 1)) = ∑ m ∈ Finset.Icc (A + 1) (B + 1), z ^ m := by
          refine Finset.sum_bij (fun n _ => n + 1)
            (fun n hn => by rw [Finset.mem_Icc] at hn ⊢; omega)
            (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, by rw [Finset.mem_Icc] at hm ⊢; omega, by rw [Finset.mem_Icc] at hm; omega⟩)
            (fun _ _ => rfl)
        rw [hshift]
        have hIcc1 : Finset.Icc (A + 1) (B + 1) = insert (B + 1) (Finset.Icc (A + 1) B) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc A B = insert A (Finset.Icc (A + 1) B) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : B + 1 ∉ Finset.Icc (A + 1) B := by simp
        have hn2 : A ∉ Finset.Icc (A + 1) B := by simp
        rw [hIcc1, Finset.sum_insert hn1, hIcc2, Finset.sum_insert hn2]
        ring
      have hnum : ‖z ^ (B + 1) - z ^ A‖ ≤ 2 := by
        calc ‖z ^ (B + 1) - z ^ A‖ ≤ ‖z ^ (B + 1)‖ + ‖z ^ A‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, norm_pow, hz_norm, one_pow, one_pow]
          _ = 2 := by norm_num
      have hden : 4 * distToInt θ ≤ ‖z - 1‖ := four_mul_distToInt_le_norm_exp_sub_one θ
      have hden_pos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hden
      have hprod : ‖z - 1‖ * ‖∑ n ∈ Finset.Icc A B, phase θ n‖ ≤ 2 := by
        rw [← norm_mul, htele]; exact hnum
      calc ‖∑ n ∈ Finset.Icc A B, phase θ n‖
          ≤ 2 / ‖z - 1‖ := (le_div_iff₀' hden_pos).mpr hprod
        _ ≤ 2 / (4 * distToInt θ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = 1 / (2 * distToInt θ) := by field_simp; ring
    · have hempty : Finset.Icc A B = ∅ := Finset.Icc_eq_empty hAB
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity

/-! ### Part 3: Vinogradov's reciprocal-distance sum bound -/

private lemma harmonic_sum_le (q : ℕ) :
    (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) ≤ Real.log (q : ℝ) + 1 := by
  induction q with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hlog_step : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have h1 : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hn_pos.ne' (by positivity)] at h1
        have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- **Vinogradov Lemma**: For `|α - a / q| ≤ 2 / q^2` with `1 ≤ q` and `Int.gcd a q = 1`,
`∑_{h=1}^H minGeom M (α * h) ≤ 16 * (H / q + 1) * (M + q * (log q + 1))`. -/
theorem vinogradov_minGeom_sum_le {α : ℝ} {q : ℕ} {a : ℤ} (hq : 1 ≤ q)
    (hcop : Int.gcd a q = 1) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2))
    (H : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (∑ h ∈ Finset.Icc 1 H, minGeom M (α * (h : ℝ))) ≤
      16 * ((H : ℝ) / (q : ℝ) + 1) * (M + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set δ : ℝ := α - (a : ℝ) / (q : ℝ)
  have hα_eq : α = (a : ℝ) / (q : ℝ) + δ := by dsimp only [δ]; ring
  have hδ : |δ| ≤ 2 / ((q : ℝ) ^ 2) := happrox
  -- Step 1: Bound a single block of length `q`: `h = b * q + r` (`1 ≤ r ≤ q`)
  have hblock : ∀ b : ℕ,
      (∑ r ∈ Finset.Icc 1 q, minGeom M (α * ((b * q + r : ℕ) : ℝ))) ≤
        7 * M + 4 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    intro b
    set tb : ℝ := (q : ℝ) * δ * ((b * q : ℕ) : ℝ)
    set ub : ℤ := round tb
    have htb : |tb - (ub : ℝ)| ≤ 1 / 2 := abs_sub_round tb
    -- Bijection `r ∈ Icc 1 q ↦ c_r := ((a * r + ub) % q).toNat ∈ range q`
    let f : ℕ → ℕ := fun r => ((a * (r : ℤ) + ub) % (q : ℤ)).toNat
    have hf_lt : ∀ r : ℕ, f r < q := by
      intro r
      have hpos_q : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
      have h1 := Int.emod_lt_of_pos (a * (r : ℤ) + ub) hpos_q
      have h2 := Int.emod_nonneg (a * (r : ℤ) + ub) hpos_q.ne'
      dsimp only [f]
      omega
    have hf_inj : Set.InjOn f (Finset.Icc 1 q : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hr₁ hr₂
      have hpos_q : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
      have hnn1 := Int.emod_nonneg (a * (r₁ : ℤ) + ub) hpos_q.ne'
      have hnn2 := Int.emod_nonneg (a * (r₂ : ℤ) + ub) hpos_q.ne'
      have hmod_eq : (a * (r₁ : ℤ) + ub) % (q : ℤ) = (a * (r₂ : ℤ) + ub) % (q : ℤ) := by
        dsimp only [f] at heq
        omega
      have hdvd : (q : ℤ) ∣ a * ((r₁ : ℤ) - (r₂ : ℤ)) := by
        have h1 : (q : ℤ) ∣ (a * (r₁ : ℤ) + ub) - (a * (r₂ : ℤ) + ub) :=
          Int.modEq_iff_dvd.mp (show (a * (r₂ : ℤ) + ub) ≡ (a * (r₁ : ℤ) + ub) [ZMOD (q : ℤ)] from hmod_eq.symm)
        simpa [mul_sub] using h1
      have hcopZ : IsCoprime (q : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
      have hdvd_diff : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := hcopZ.dvd_of_dvd_mul_left hdvd
      rcases hdvd_diff with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    -- Lower bound on `distToInt (α * (b * q + r))` in terms of `d_r = min (f r) (q - f r)`
    have hdist_lb : ∀ r ∈ Finset.Icc 1 q, 4 ≤ min (f r) (q - f r) →
        ((min (f r) (q - f r) : ℕ) : ℝ) / (4 * (q : ℝ)) ≤ distToInt (α * ((b * q + r : ℕ) : ℝ)) := by
      intro r hr hd4
      rw [Finset.mem_Icc] at hr
      set c := f r
      have hc_lt : c < q := hf_lt r
      have hpos_q : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
      have hmod_rel : ∃ m : ℤ, a * (r : ℤ) + ub = (c : ℤ) + m * (q : ℤ) := by
        refine ⟨(a * (r : ℤ) + ub) / (q : ℤ), ?_⟩
        have hdiv := Int.emod_add_mul_ediv (a * (r : ℤ) + ub) (q : ℤ)
        have hnn := Int.emod_nonneg (a * (r : ℤ) + ub) hpos_q.ne'
        have hc_eq : (c : ℤ) = (a * (r : ℤ) + ub) % (q : ℤ) := Int.toNat_of_nonneg hnn
        rw [hc_eq]; linarith
      obtain ⟨m, hm⟩ := hmod_rel
      set εr : ℝ := (q : ℝ) * δ * (r : ℝ)
      have hεr : |εr| ≤ 2 := by
        dsimp only [εr]
        rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)]
        have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.2
        calc (q : ℝ) * |δ| * (r : ℝ) ≤ (q : ℝ) * (2 / ((q : ℝ) ^ 2)) * (q : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hδ hq_pos.le
              exact mul_le_mul h1 hrq (Nat.cast_nonneg r) (by positivity)
          _ = 2 := by field_simp [hq_pos.ne']
      have hα_rew : α * ((b * q + r : ℕ) : ℝ) =
          ((a * (b : ℤ) + m : ℤ) : ℝ) + ((c : ℝ) + (tb - (ub : ℝ)) + εr) / (q : ℝ) := by
        have hmR : (a : ℝ) * (r : ℝ) + (ub : ℝ) = (c : ℝ) + (m : ℝ) * (q : ℝ) := by
          exact_mod_cast hm
        rw [hα_eq]
        dsimp only [tb, εr]
        push_cast
        field_simp [hq_pos.ne']
        linear_combination hmR
      rw [hα_rew, add_comm ((a * (b : ℤ) + m : ℤ) : ℝ), distToInt_add_int]
      -- Now `|((c + (tb - ub) + εr) / q) - k| ≥ (min c (q - c) - 5/2) / q` for EVERY integer `k`!
      unfold distToInt
      set k : ℤ := round (((c : ℝ) + (tb - (ub : ℝ)) + εr) / (q : ℝ))
      have hshift_bd : |(tb - (ub : ℝ)) + εr| ≤ 5 / 2 := by
        calc |(tb - (ub : ℝ)) + εr| ≤ |tb - (ub : ℝ)| + |εr| := abs_add_le _ _
          _ ≤ 1 / 2 + 2 := add_le_add htb hεr
          _ = 5 / 2 := by norm_num
      have hnum_lb : ((min c (q - c) : ℕ) : ℝ) - 5 / 2 ≤ |(c : ℝ) + ((tb - (ub : ℝ)) + εr) - (k : ℝ) * (q : ℝ)| := by
        have hck : ((min c (q - c) : ℕ) : ℝ) ≤ |(c : ℝ) - (k : ℝ) * (q : ℝ)| := by
          by_cases hk0 : k ≤ 0
          · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
            have h1 : (c : ℝ) ≤ (c : ℝ) - (k : ℝ) * (q : ℝ) := by nlinarith only [hkR, hq_pos]
            have h2 : ((min c (q - c) : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast min_le_left c (q - c)
            rw [abs_of_nonneg (by linarith only [h1, Nat.cast_nonneg (α := ℝ) c])]
            linarith only [h1, h2]
          · have hk1 : 1 ≤ k := by omega
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have h1 : (q : ℝ) - (c : ℝ) ≤ (k : ℝ) * (q : ℝ) - (c : ℝ) := by nlinarith only [hkR, hq_pos]
            have h2 : ((min c (q - c) : ℕ) : ℝ) ≤ (q : ℝ) - (c : ℝ) := by
              have : min c (q - c) ≤ q - c := min_le_right c (q - c)
              have hcR : ((q - c : ℕ) : ℝ) = (q : ℝ) - (c : ℝ) := Nat.cast_sub hc_lt.le
              rw [← hcR]; exact_mod_cast this
            have hneg : (c : ℝ) - (k : ℝ) * (q : ℝ) ≤ 0 := by
              have hc_le : (c : ℝ) ≤ (q : ℝ) := by exact_mod_cast hc_lt.le
              nlinarith only [hkR, hq_pos, hc_le]
            rw [abs_of_nonpos hneg]
            linarith only [h1, h2]
        have htri := abs_sub_abs_le_abs_sub ((c : ℝ) - (k : ℝ) * (q : ℝ)) (-((tb - (ub : ℝ)) + εr))
        rw [sub_neg_eq_add, abs_neg] at htri
        have hrew : (c : ℝ) - (k : ℝ) * (q : ℝ) + ((tb - (ub : ℝ)) + εr) =
            (c : ℝ) + ((tb - (ub : ℝ)) + εr) - (k : ℝ) * (q : ℝ) := by ring
        rw [hrew] at htri
        linarith
      have hdiv_eq : |((c : ℝ) + (tb - (ub : ℝ)) + εr) / (q : ℝ) - (k : ℝ)| =
          |(c : ℝ) + ((tb - (ub : ℝ)) + εr) - (k : ℝ) * (q : ℝ)| / (q : ℝ) := by
        rw [show ((c : ℝ) + (tb - (ub : ℝ)) + εr) / (q : ℝ) - (k : ℝ) =
          ((c : ℝ) + ((tb - (ub : ℝ)) + εr) - (k : ℝ) * (q : ℝ)) / (q : ℝ) by
            field_simp [hq_pos.ne']; ring, abs_div, abs_of_pos hq_pos]
      rw [hdiv_eq]
      have hd4R : (4 : ℝ) ≤ ((min c (q - c) : ℕ) : ℝ) := by exact_mod_cast hd4
      calc ((min c (q - c) : ℕ) : ℝ) / (4 * (q : ℝ))
          = (((min c (q - c) : ℕ) : ℝ) / 4) / (q : ℝ) := by ring
        _ ≤ (((min c (q - c) : ℕ) : ℝ) - 5 / 2) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hq_pos.le
        _ ≤ |(c : ℝ) + ((tb - (ub : ℝ)) + εr) - (k : ℝ) * (q : ℝ)| / (q : ℝ) :=
            div_le_div_of_nonneg_right hnum_lb hq_pos.le
    -- Split `Icc 1 q` into `min (f r) (q - f r) ≤ 3` and `≥ 4`
    let S_lo := (Finset.Icc 1 q).filter (fun r => min (f r) (q - f r) ≤ 3)
    let S_hi := (Finset.Icc 1 q).filter (fun r => ¬ min (f r) (q - f r) ≤ 3)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 q) (fun r => min (f r) (q - f r) ≤ 3)]
    have hlo_card : S_lo.card ≤ 7 := by
      have hinj_lo : Set.InjOn f (S_lo : Set ℕ) :=
        hf_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      let T' : Finset ℕ := Finset.Icc 0 3 ∪ Finset.Ico (q - 3) q
      have hsub' : S_lo.image f ⊆ T' := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
        have hcond : min (f r) (q - f r) ≤ 3 := (Finset.mem_filter.mp hr).2
        have hlt := hf_lt r
        simp only [T', Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
        omega
      have hT'_card : T'.card ≤ 7 := by
        calc T'.card ≤ (Finset.Icc 0 3).card + (Finset.Ico (q - 3) q).card := Finset.card_union_le _ _
          _ ≤ 4 + 3 := by
              have h1 : (Finset.Icc 0 3).card = 4 := by decide
              have h2 : (Finset.Ico (q - 3) q).card ≤ 3 := by rw [Nat.card_Ico]; omega
              omega
          _ = 7 := rfl
      calc S_lo.card = (S_lo.image f).card := (Finset.card_image_of_injOn hinj_lo).symm
        _ ≤ T'.card := Finset.card_le_card hsub'
        _ ≤ 7 := hT'_card
    have hlo_sum : (∑ r ∈ S_lo, minGeom M (α * ((b * q + r : ℕ) : ℝ))) ≤ 7 * M := by
      calc (∑ r ∈ S_lo, minGeom M (α * ((b * q + r : ℕ) : ℝ)))
          ≤ ∑ _r ∈ S_lo, M := Finset.sum_le_sum fun r _ => minGeom_le_left M _
        _ = (S_lo.card : ℝ) * M := by simp
        _ ≤ 7 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hlo_card) hM
    have hhi_sum : (∑ r ∈ S_hi, minGeom M (α * ((b * q + r : ℕ) : ℝ))) ≤
        4 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
      have hterm : ∀ r ∈ S_hi, minGeom M (α * ((b * q + r : ℕ) : ℝ)) ≤
          2 * (q : ℝ) / ((min (f r) (q - f r) : ℕ) : ℝ) := by
        intro r hr
        have hrI : r ∈ Finset.Icc 1 q := (Finset.mem_filter.mp hr).1
        have hd4 : 4 ≤ min (f r) (q - f r) := by
          have := (Finset.mem_filter.mp hr).2; omega
        have hd_pos : (0 : ℝ) < ((min (f r) (q - f r) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < min (f r) (q - f r))
        have hlb := hdist_lb r hrI hd4
        have hdist_pos : 0 < distToInt (α * ((b * q + r : ℕ) : ℝ)) := lt_of_lt_of_le (by positivity) hlb
        calc minGeom M (α * ((b * q + r : ℕ) : ℝ))
            ≤ 1 / (2 * distToInt (α * ((b * q + r : ℕ) : ℝ))) := minGeom_le_right hdist_pos
          _ ≤ 1 / (2 * (((min (f r) (q - f r) : ℕ) : ℝ) / (4 * (q : ℝ)))) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hlb (by norm_num))
          _ = 2 * (q : ℝ) / ((min (f r) (q - f r) : ℕ) : ℝ) := by field_simp [hq_pos.ne', hd_pos.ne']; ring
      -- Bound `∑_{r ∈ S_hi} 2q / min(f r, q - f r) ≤ ∑_{c ∈ range q, 4 ≤ min c (q-c)} 2q / min c (q-c)`
      have hinj_hi : Set.InjOn f (S_hi : Set ℕ) :=
        hf_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hsum_img : (∑ r ∈ S_hi, 2 * (q : ℝ) / ((min (f r) (q - f r) : ℕ) : ℝ)) =
          ∑ c ∈ S_hi.image f, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun c : ℕ => 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ))
          (fun x hx y hy h => hinj_hi hx hy h)).symm
      -- Split `S_hi.image f` into `c ≤ q - c` (maps injectively to `Icc 1 q` by `id`) and `q - c < c` (by `c ↦ q - c`)
      let C1 := (S_hi.image f).filter (fun c => c ≤ q - c)
      let C2 := (S_hi.image f).filter (fun c => ¬ c ≤ q - c)
      have hC1_sub : C1 ⊆ Finset.Icc 1 q := by
        intro c hc
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).1 with ⟨r, hr, rfl⟩
        have hd4 : 4 ≤ min (f r) (q - f r) := by have := (Finset.mem_filter.mp hr).2; omega
        have hlt := hf_lt r
        rw [Finset.mem_Icc]; omega
      have hC1_sum : (∑ c ∈ C1, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) ≤
          2 * (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]
        have heq : ∑ c ∈ C1, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ) =
            ∑ c ∈ C1, 2 * (q : ℝ) * ((1 : ℝ) / (c : ℝ)) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [min_eq_left (Finset.mem_filter.mp hc).2]; ring
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hC1_sub fun _ _ _ => by positivity
      have hC2_sum : (∑ c ∈ C2, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) ≤
          2 * (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]
        have hsub2 : C2.image (fun c => q - c) ⊆ Finset.Icc 1 q := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).1 with ⟨r, hr, rfl⟩
          have hd4 : 4 ≤ min (f r) (q - f r) := by have := (Finset.mem_filter.mp hr).2; omega
          have hlt := hf_lt r
          rw [Finset.mem_Icc]; omega
        have hinj2 : Set.InjOn (fun c => q - c) (C2 : Set ℕ) := by
          intro c₁ hc₁ c₂ hc₂ heq
          dsimp only at heq
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₁).1 with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₂).1 with ⟨r₂, _, rfl⟩
          have h1 := hf_lt r₁; have h2 := hf_lt r₂
          omega
        have heq : ∑ c ∈ C2, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ) =
            ∑ j ∈ C2.image (fun c => q - c), 2 * (q : ℝ) * ((1 : ℝ) / (j : ℝ)) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj2 hx hy h)]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hgt : q - c ≤ c := by have := (Finset.mem_filter.mp hc).2; omega
          rw [min_eq_right hgt]; ring
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity
      calc (∑ r ∈ S_hi, minGeom M (α * ((b * q + r : ℕ) : ℝ)))
          ≤ ∑ r ∈ S_hi, 2 * (q : ℝ) / ((min (f r) (q - f r) : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = ∑ c ∈ S_hi.image f, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ) := hsum_img
        _ = (∑ c ∈ C1, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) +
            (∑ c ∈ C2, 2 * (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ 2 * (q : ℝ) * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) +
            2 * (q : ℝ) * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) := add_le_add hC1_sum hC2_sum
        _ = 4 * (q : ℝ) * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) := by ring
        _ ≤ 4 * (q : ℝ) * (Real.log (q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le q) (by positivity)
    exact add_le_add hlo_sum hhi_sum
  -- Step 2: Cover `Icc 1 H` by `B = H / q + 1` consecutive blocks of length `q`
  set B : ℕ := H / q + 1
  have hcover : Finset.Icc 1 H ⊆ (Finset.range B ×ˢ Finset.Icc 1 q).image (fun br : ℕ × ℕ => br.1 * q + br.2) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    refine Finset.mem_image.mpr ⟨((h - 1) / q, (h - 1) % q + 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_range]
      have h1 : (h - 1) / q ≤ H / q := Nat.div_le_div_right (by omega)
      dsimp only [B]; omega
    · rw [Finset.mem_Icc]
      have hmod := Nat.mod_lt (h - 1) (by omega : 0 < q)
      omega
    · dsimp only
      have hdiv := Nat.div_add_mod (h - 1) q
      rw [mul_comm ((h - 1) / q) q]
      omega
  have hB_le : (B : ℝ) ≤ (H : ℝ) / (q : ℝ) + 1 := by
    dsimp only [B]; push_cast
    have hdiv : ((H / q : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self H q
    linarith
  have hinj_cover : Set.InjOn (fun br : ℕ × ℕ => br.1 * q + br.2)
      ((Finset.range B ×ˢ Finset.Icc 1 q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨b₁, r₁⟩ h1 ⟨b₂, r₂⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at h1 h2
    dsimp only at heq
    have h1' : q * b₁ + (r₁ - 1) = q * b₂ + (r₂ - 1) := by
      rw [mul_comm q b₁, mul_comm q b₂]
      omega
    have hq_eq : b₁ = b₂ := by
      have d1 := congrArg (· / q) h1'
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at d1
      omega
    subst hq_eq
    have hr_eq : r₁ = r₂ := by omega
    rw [hr_eq]
  have hlog_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    linarith
  calc (∑ h ∈ Finset.Icc 1 H, minGeom M (α * (h : ℝ)))
      ≤ ∑ h ∈ (Finset.range B ×ˢ Finset.Icc 1 q).image (fun br : ℕ × ℕ => br.1 * q + br.2),
          minGeom M (α * (h : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => minGeom_nonneg hM _
    _ = ∑ br ∈ Finset.range B ×ˢ Finset.Icc 1 q, minGeom M (α * ((br.1 * q + br.2 : ℕ) : ℝ)) :=
        Finset.sum_image (fun x hx y hy h => hinj_cover hx hy h)
    _ = ∑ b ∈ Finset.range B, ∑ r ∈ Finset.Icc 1 q, minGeom M (α * ((b * q + r : ℕ) : ℝ)) :=
        Finset.sum_product _ _ _
    _ ≤ ∑ _b ∈ Finset.range B, (7 * M + 4 * (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
        Finset.sum_le_sum fun b _ => hblock b
    _ = (B : ℝ) * (7 * M + 4 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((H : ℝ) / (q : ℝ) + 1) * (16 * (M + (q : ℝ) * (Real.log (q : ℝ) + 1))) := by
        refine mul_le_mul hB_le ?_ (by positivity) (by positivity)
        nlinarith
    _ = 16 * ((H : ℝ) / (q : ℝ) + 1) * (M + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by ring

/-! ### Part 4: Weyl squaring bound for quadratic exponential sums -/

/-- **Weyl Squaring**: `‖∑_{x=1}^M e(θ x^2)‖^2 ≤ M + 2 * ∑_{h=1}^M minGeom M (2 * θ * h)`. -/
theorem norm_quad_phase_sum_sq_le (θ : ℝ) (M : ℕ) :
    ‖∑ x ∈ Finset.Icc 1 M, phase θ (x ^ 2)‖ ^ 2 ≤
      (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, minGeom (M : ℝ) (2 * θ * (h : ℝ)) := by
  set S : ℂ := ∑ x ∈ Finset.Icc 1 M, phase θ (x ^ 2)
  have hsq_re : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hmul : S * starRingEnd ℂ S =
      ∑ x ∈ Finset.Icc 1 M, ∑ y ∈ Finset.Icc 1 M, phase θ (x ^ 2) * starRingEnd ℂ (phase θ (y ^ 2)) := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  -- Partition `Icc 1 M ×ˢ Icc 1 M` into `x = y`, `y < x`, `x < y`
  have hdiag : ∀ x : ℕ, phase θ (x ^ 2) * starRingEnd ℂ (phase θ (x ^ 2)) = 1 := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase, one_pow, Complex.ofReal_one]
  have hpair_prod : S * starRingEnd ℂ S =
      (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 = p.2),
        phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))) +
      (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1),
        phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))) +
      (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 < p.2),
        phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))) := by
    rw [hmul, ← Finset.sum_product']
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) (fun p => p.1 = p.2)]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.2 < p.1)]
    congr 1
    · congr 1; ext ⟨x, y⟩; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
    · congr 1; ext ⟨x, y⟩; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
  -- Diagonal equals `M`
  have hT_diag : (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 = p.2),
      phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))) = (M : ℂ) := by
    have hbij : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 = p.2) =
        (Finset.Icc 1 M).image (fun x => (x, x)) := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    simp [hdiag]
  -- Upper triangle (`y < x`): write `x = y + h`, `h ∈ Icc 1 M`, `y ∈ Icc 1 (M - h)`
  have hT_upper : ‖∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1),
      phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))‖ ≤
      ∑ h ∈ Finset.Icc 1 M, minGeom (M : ℝ) (2 * θ * (h : ℝ)) := by
    let U := (Finset.Icc 1 M).biUnion fun h => (Finset.Icc 1 (M - h)).image fun y => (y + h, y)
    have hU_eq : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1) = U := by
      ext ⟨x, y⟩
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx1, hxM⟩, ⟨hy1, hyM⟩⟩, hyx⟩
        exact ⟨x - y, ⟨by omega, by omega⟩, y, ⟨hy1, by omega⟩, by omega, rfl⟩
      · rintro ⟨h, ⟨hh1, hhM⟩, y', ⟨hy1, hyM⟩, rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hy1, by omega⟩⟩, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ)
        (fun h => (Finset.Icc 1 (M - h)).image fun y => (y + h, y)) := by
      intro h₁ _ h₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨y₂, _, hmk⟩
      have h1 := (Prod.mk.inj hmk).1
      have h2 := (Prod.mk.inj hmk).2
      omega
    rw [hU_eq, Finset.sum_biUnion hdisj]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    rw [Finset.sum_image (fun y₁ _ y₂ _ heq => (Prod.mk.inj heq).2)]
    have hfactor : (∑ y ∈ Finset.Icc 1 (M - h),
        phase θ ((y + h) ^ 2) * starRingEnd ℂ (phase θ (y ^ 2))) =
        phase θ (h ^ 2) * ∑ y ∈ Finset.Icc 1 (M - h), phase (2 * θ * (h : ℝ)) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold phase
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hfactor, norm_mul, norm_phase, one_mul]
    refine norm_geom_phase_sum_le (2 * θ * (h : ℝ)) 1 (M - h) ?_
    rw [Nat.card_Icc]; exact_mod_cast (by omega : M - h + 1 - 1 ≤ M)
  -- Lower triangle (`x < y`) is the complex conjugate of upper triangle
  have hT_lower_eq : (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 < p.2),
      phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))) =
      starRingEnd ℂ (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1),
        phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))) := by
    rw [map_sum]
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun p₁ _ p₂ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
      (fun p _ => by rw [map_mul, starRingEnd_self_apply, mul_comm])
  have hre_le : (S * starRingEnd ℂ S).re ≤
      (M : ℝ) + 2 * ‖∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1),
        phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2))‖ := by
    rw [hpair_prod, hT_diag, hT_lower_eq]
    simp only [Complex.add_re, Complex.natCast_re, Complex.conj_re]
    linarith [Complex.re_le_norm (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1),
      phase θ (p.1 ^ 2) * starRingEnd ℂ (phase θ (p.2 ^ 2)))]
  rw [hsq_re]
  linarith

/-! ### Part 5: Pointwise Gaussian divisor bound `gTau z ≤ C_div * (gnorm z)^(1/200)` -/

/-- Number of primary Gaussian integers of exact norm `n`. -/
def gRepCount (n : ℕ) : ℕ :=
  ((gPrimaryBall n).filter (fun z => gnorm z = n)).card

lemma gRepCount_le_gTau_natCast {n : ℕ} (hn : 1 ≤ n) :
    gRepCount n ≤ gTau (n : GaussianInt) := by
  unfold gRepCount gTau
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, mem_gPrimaryBall] at hz
  refine mem_gDivisors.mpr ⟨by exact_mod_cast (by omega : n ≠ 0), hz.1.1, ?_⟩
  refine ⟨star z, ?_⟩
  rw [mul_star_eq_gnorm, hz.2]

/-- Elementary per-prime bound: for `g ≥ 2` and `e : ℕ`:
- if `g ≥ 2^200`, `(e + 1) ≤ ((g^e : ℝ)) ^ (1/200)`;
- in all cases (`g ≥ 2`), `(e + 1) ≤ 400 * ((g^e : ℝ)) ^ (1/200)`. -/
private lemma succ_le_rpow_factor {g e : ℕ} (hg : 2 ≤ g) :
    (e + 1 : ℝ) ≤ (if 2 ^ 200 ≤ g then 1 else 400) * Real.rpow ((g ^ e : ℕ) : ℝ) (1 / 200 : ℝ) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  change (e + 1 : ℝ) ≤ (if 2 ^ 200 ≤ g then 1 else 400) * ((g ^ e : ℕ) : ℝ) ^ (1 / 200 : ℝ)
  have hpow_rw : ((g ^ e : ℕ) : ℝ) ^ (1 / 200 : ℝ) = ((g : ℝ) ^ (1 / 200 : ℝ)) ^ e := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (g : ℝ) e, ← Real.rpow_mul hg_pos.le,
      mul_comm, Real.rpow_mul hg_pos.le, Real.rpow_natCast]
  rw [hpow_rw]
  split_ifs with hbig
  · rw [one_mul]
    have hbase : (2 : ℝ) ≤ (g : ℝ) ^ (1 / 200 : ℝ) := by
      have h1 : (2 : ℝ) ^ (200 : ℕ) ≤ (g : ℝ) := by exact_mod_cast hbig
      have h2 := Real.rpow_le_rpow (pow_nonneg (by norm_num) 200) h1 (by norm_num : (0 : ℝ) ≤ 1 / 200)
      have h3 : ((2 : ℝ) ^ (200 : ℕ)) ^ (1 / 200 : ℝ) = 2 := by
        rw [← Real.rpow_natCast (2 : ℝ) 200, ← Real.rpow_mul (by norm_num),
          show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one]
      exact h3 ▸ h2
    have he2 : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
      have : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    exact he2.trans (pow_le_pow_left₀ (by norm_num) hbase e)
  · have hbase : (1 : ℝ) + 1 / 400 ≤ (g : ℝ) ^ (1 / 200 : ℝ) := by
      have h2g : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have h1 : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ (g : ℝ) ^ (1 / 200 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h2g (by norm_num)
      have h2 : (1 : ℝ) + 1 / 400 ≤ (2 : ℝ) ^ (1 / 200 : ℝ) := by
        have hexp : ((1 : ℝ) + 1 / 400) ^ (200 : ℕ) ≤ 2 := by
          have hadd := Real.add_one_le_exp (1 / 400 : ℝ)
          have hpow := pow_le_pow_left₀ (by norm_num) (by linarith : (1 : ℝ) + 1 / 400 ≤ Real.exp (1 / 400)) 200
          rw [← Real.exp_nat_mul] at hpow
          have hhalf : Real.exp ((200 : ℕ) * (1 / 400 : ℝ)) ≤ 2 := by
            have h1 : ((200 : ℕ) * (1 / 400 : ℝ)) = 1 / 2 := by norm_num
            rw [h1]
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he4 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          exact hpow.trans hhalf
        have hr := Real.rpow_le_rpow (pow_nonneg (by norm_num) 200) hexp (by norm_num : (0 : ℝ) ≤ 1 / 200)
        have hleft : (((1 : ℝ) + 1 / 400) ^ (200 : ℕ)) ^ (1 / 200 : ℝ) = 1 + 1 / 400 := by
          rw [← Real.rpow_natCast _ 200, ← Real.rpow_mul (by norm_num),
            show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one]
        exact hleft ▸ hr
      exact h2.trans h1
    have hbern : 1 + (e : ℝ) * (1 / 400 : ℝ) ≤ ((1 : ℝ) + 1 / 400) ^ e :=
      one_add_mul_le_pow (by norm_num) e
    have hpow := pow_le_pow_left₀ (by norm_num) hbase e
    linarith only [hbern, hpow]

/-- **Pointwise Gaussian Divisor Bound**: There is an absolute constant `C_div > 0` such that
`(gTau z : ℝ) ≤ C_div * (gnorm z) ^ (1 / 200)` for every nonzero Gaussian integer `z`. -/
theorem exists_gTau_rpow_bound :
    ∃ C_div : ℝ, 0 < C_div ∧ ∀ z : GaussianInt, z ≠ 0 →
      (gTau z : ℝ) ≤ C_div * Real.rpow (gnorm z : ℝ) (1 / 200 : ℝ) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N : ℕ, ∀ s : Finset GaussianInt,
      (∀ p ∈ s, IsPrimary p ∧ gnorm p ≤ 2 ^ 200) → s.card ≤ N :=
    ⟨(gPrimaryBall (2 ^ 200)).card, fun s hs =>
      Finset.card_le_card fun p hp => mem_gPrimaryBall.mpr (hs p hp)⟩
  refine ⟨(400 : ℝ) ^ N₀, pow_pos (by norm_num) N₀, fun z hz => ?_⟩
  rw [gTau_eq_prod_gPrimeFactors hz, gnorm_eq_prod_gPrimeFactors hz, Nat.cast_prod, Nat.cast_prod]
  have hprod_rpow : Real.rpow (∏ p ∈ gPrimeFactors z, ((gnorm p ^ gVal z p : ℕ) : ℝ)) (1 / 200 : ℝ) =
      ∏ p ∈ gPrimeFactors z, Real.rpow ((gnorm p ^ gVal z p : ℕ) : ℝ) (1 / 200 : ℝ) := by
    have hgen : ∀ (s : Finset GaussianInt) (f : GaussianInt → ℝ), (∀ x ∈ s, 0 ≤ f x) →
        (∏ x ∈ s, f x) ^ (1 / 200 : ℝ) = ∏ x ∈ s, (f x) ^ (1 / 200 : ℝ) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat,
          Real.mul_rpow (hf a (Finset.mem_insert_self a t))
            (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
          ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
    exact hgen (gPrimeFactors z) (fun p => ((gnorm p ^ gVal z p : ℕ) : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
  rw [hprod_rpow]
  have hterm : ∀ p ∈ gPrimeFactors z,
      ((gVal z p + 1 : ℕ) : ℝ) ≤
        (if 2 ^ 200 ≤ gnorm p then (1 : ℝ) else 400) *
          Real.rpow ((gnorm p ^ gVal z p : ℕ) : ℝ) (1 / 200 : ℝ) := by
    intro p hp
    have hpp : IsPrimaryPrime p := (mem_gPrimeFactors.mp hp).2.1
    simpa [Nat.cast_add, Nat.cast_one] using succ_le_rpow_factor (e := gVal z p) (gnorm_prime_ge_two hpp.2)
  have hprod_le : (∏ p ∈ gPrimeFactors z, ((gVal z p + 1 : ℕ) : ℝ)) ≤
      (∏ p ∈ gPrimeFactors z, (if 2 ^ 200 ≤ gnorm p then (1 : ℝ) else 400)) *
      (∏ p ∈ gPrimeFactors z, Real.rpow ((gnorm p ^ gVal z p : ℕ) : ℝ) (1 / 200 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    have hgen_le : ∀ (s : Finset GaussianInt) (f g : GaussianInt → ℝ),
        (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
              (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
          ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
    exact hgen_le (gPrimeFactors z) _ _ (fun _ _ => Nat.cast_nonneg _) hterm
  have hconst_le : (∏ p ∈ gPrimeFactors z, (if 2 ^ 200 ≤ gnorm p then (1 : ℝ) else 400)) ≤
      (400 : ℝ) ^ N₀ := by
    let S_small := (gPrimeFactors z).filter (fun p => ¬ 2 ^ 200 ≤ gnorm p)
    have hcard : S_small.card ≤ N₀ := hN₀ S_small fun p hp =>
      ⟨(mem_gPrimeFactors.mp (Finset.mem_filter.mp hp).1).2.1.1,
        le_of_not_ge (Finset.mem_filter.mp hp).2⟩
    have hsplit : (∏ p ∈ gPrimeFactors z, (if 2 ^ 200 ≤ gnorm p then (1 : ℝ) else 400)) =
        (400 : ℝ) ^ S_small.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not (gPrimeFactors z) (fun p => 2 ^ 200 ≤ gnorm p)]
      have h1 : (∏ p ∈ (gPrimeFactors z).filter (fun p => 2 ^ 200 ≤ gnorm p),
          (if 2 ^ 200 ≤ gnorm p then (1 : ℝ) else 400)) = 1 :=
        Finset.prod_eq_one fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2
      have h2 : (∏ p ∈ S_small, (if 2 ^ 200 ≤ gnorm p then (1 : ℝ) else 400)) = (400 : ℝ) ^ S_small.card := by
        calc (∏ p ∈ S_small, (if 2 ^ 200 ≤ gnorm p then (1 : ℝ) else 400))
            = ∏ _p ∈ S_small, (400 : ℝ) := Finset.prod_congr rfl fun p hp =>
                ite_eq_right (Finset.mem_filter.mp hp).2
          _ = (400 : ℝ) ^ S_small.card := by simp
      rw [h1, one_mul, h2]
    rw [hsplit]
    exact pow_le_pow_right₀ (by norm_num) hcard
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hconst_le (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Pointwise bound on `gTau (n : GaussianInt)` and `gRepCount n`: both `≤ C_div * n ^ (1 / 100)`. -/
lemma gTau_natCast_le_of_bound {C_div : ℝ}
    (hC : ∀ z : GaussianInt, z ≠ 0 → (gTau z : ℝ) ≤ C_div * Real.rpow (gnorm z : ℝ) (1 / 200 : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    (gTau (n : GaussianInt) : ℝ) ≤ C_div * Real.rpow (n : ℝ) (1 / 100 : ℝ) := by
  have h1 := hC (n : GaussianInt) (by exact_mod_cast (by omega : n ≠ 0))
  change (gTau (n : GaussianInt) : ℝ) ≤ C_div * ((gnorm (n : GaussianInt) : ℝ) ^ (1 / 200 : ℝ)) at h1
  change (gTau (n : GaussianInt) : ℝ) ≤ C_div * ((n : ℝ) ^ (1 / 100 : ℝ))
  rw [gnorm_natCast, Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2,
    ← Real.rpow_mul (Nat.cast_nonneg n), show ((2 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 / 100 by norm_num] at h1
  exact h1

lemma gRepCount_le_of_bound {C_div : ℝ}
    (hC : ∀ z : GaussianInt, z ≠ 0 → (gTau z : ℝ) ≤ C_div * Real.rpow (gnorm z : ℝ) (1 / 200 : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    (gRepCount n : ℝ) ≤ C_div * Real.rpow (n : ℝ) (1 / 100 : ℝ) :=
  (by exact_mod_cast gRepCount_le_gTau_natCast hn : (gRepCount n : ℝ) ≤ (gTau (n : GaussianInt) : ℝ)).trans
    (gTau_natCast_le_of_bound hC hn)

end

end GaussianNormMinor
