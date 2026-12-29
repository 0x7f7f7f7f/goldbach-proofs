import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Defs
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.TwoSquaresUnique
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Stage2HeckeGRH
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.PerronContourShift
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 Contract: Small-Denominator (`1 ≤ q ≤ X^(1/5)`) Explicit Hecke Prime Sum Bound

Combines Stage 2 (`stage2_gaussian_grossen_log_analytic`) and Stage 3B
(`norm_twistedHeckePrimeSum_le`) with Dirichlet character orthogonality
(`DirichletCharacter.sum_char_inv_mul_char_eq`) and discrete Abel summation to prove
the Stage 3 contract:

For all sufficiently large `X`, `1 ≤ k ≤ fourierCutoff X`, `1 ≤ q ≤ X^(1/5)`, and
`|α - a / q| ≤ 2 / (q * X^(4/5))`,
`‖heckePrimeSum k X α‖ ≤ C₃ * X^(49/50)`.

Because `k ≥ 1`, there is no pole at `s = 1` for any character (even principal), and
the trivial character-sum bound `φ(q) ≤ q` yields `O(X^(75/100) * (log X)^2) ≪ X^(49/50)`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Complex

noncomputable section

/-! ### Part 1: Additive character `e(a * p / q)` and phase difference bound -/

private def addCharQ (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp (((2 * Real.pi * (x.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_addCharQ (q : ℕ) (x : ZMod q) : ‖addCharQ q x‖ = 1 := by
  unfold addCharQ
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phase_rat_eq_addCharQ (q : ℕ) [NeZero q] (a : ℤ) (p : ℕ) :
    phase ((a : ℝ) / (q : ℝ)) p = addCharQ q ((a : ZMod q) * (p : ZMod q)) := by
  unfold phase addCharQ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  set x : ZMod q := (a : ZMod q) * (p : ZMod q)
  have hcast : ((a * (p : ℤ) : ℤ) : ZMod q) = ((x.val : ℤ) : ZMod q) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (q : ℤ) ∣ (x.val : ℤ) - a * (p : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (a * (p : ℤ)) (x.val : ℤ) q).mp hcast
  rcases hdvd with ⟨m, hm⟩
  have hdiff_int : (a : ℝ) * (p : ℝ) - (x.val : ℝ) = -((m : ℤ) : ℝ) * (q : ℝ) := by
    have : a * (p : ℤ) - (x.val : ℤ) = -m * (q : ℤ) := by linarith
    have hc : ((a * (p : ℤ) - (x.val : ℤ) : ℤ) : ℝ) = ((-m * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hc
    exact hc
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  have hreal : 2 * Real.pi * ((a : ℝ) / (q : ℝ)) * (p : ℝ) =
      2 * Real.pi * (x.val : ℝ) / (q : ℝ) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
    have hmul : (a : ℝ) * (p : ℝ) = (x.val : ℝ) + ((-m : ℤ) : ℝ) * (q : ℝ) := by
      push_cast at hdiff_int ⊢
      linarith
    calc 2 * Real.pi * ((a : ℝ) / (q : ℝ)) * (p : ℝ)
        = 2 * Real.pi * ((a : ℝ) * (p : ℝ)) / (q : ℝ) := by ring
      _ = 2 * Real.pi * ((x.val : ℝ) + ((-m : ℤ) : ℝ) * (q : ℝ)) / (q : ℝ) := by rw [hmul]
      _ = 2 * Real.pi * (x.val : ℝ) / (q : ℝ) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
          field_simp [hq_ne]
  rw [hreal]
  push_cast
  ring

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr hsin
    rw [sq_abs]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_phase_sub_succ_le (β : ℝ) (n : ℕ) :
    ‖phase β n - phase β (n + 1)‖ ≤ 2 * Real.pi * |β| := by
  have hmul : phase β (n + 1) = phase β n * Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, show phase β n - phase β n * Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) =
      -(phase β n * (Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) - 1)) by ring,
    norm_neg, norm_mul, norm_phase, one_mul]
  calc ‖Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.pi * β| := norm_exp_I_sub_one_le _
    _ = 2 * Real.pi * |β| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-! ### Part 2: Discrete Abel summation for twisted prime sums -/

private lemma twistedHeckePrimeSum_eq_zero_of_lt_five {q k n : ℕ} (χ : DirichletCharacter ℂ q)
    (hn : n ≤ 4) : twistedHeckePrimeSum q k n χ = 0 := by
  unfold twistedHeckePrimeSum
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  omega

private lemma twistedHeckePrimeSum_succ {q k n : ℕ} (χ : DirichletCharacter ℂ q) (hn : 1 ≤ n) :
    twistedHeckePrimeSum q k (n + 1) χ - twistedHeckePrimeSum q k n χ =
      if (n + 1).Prime ∧ (n + 1) % 4 = 1 then
        ((Real.log ((n + 1 : ℕ) : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle (n + 1)) : ℝ) : ℂ) *
          χ ((n + 1 : ℕ) : ZMod q)
      else 0 := by
  unfold twistedHeckePrimeSum
  have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n + 1 ∉ Finset.Icc 2 n := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with hcond
  · rw [Finset.sum_insert (fun hm => hnotmem (Finset.mem_of_mem_filter _ hm)), add_sub_cancel_right]
  · rw [sub_self]

private lemma abel_sum_identity (T : ℕ → ℂ) (f : ℕ → ℂ) (hT1 : T 1 = 0) :
    ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Finset.Icc 2 N, (T n - T (n - 1)) * f n) =
        T N * f N + ∑ n ∈ Finset.Icc 2 (N - 1), T n * (f n - f (n + 1)) := by
  intro N hN
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      simp [hT1]
    · have hm2 : 2 ≤ m := by omega
      have hIcc1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Icc 2 m := by simp
      have hIcc2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
      rw [hIcc1, Finset.sum_insert hnot1, ih hm2, Nat.add_sub_cancel, hIcc2,
        Finset.sum_insert hnot2]
      ring

private lemma norm_abel_twistedHecke_le {q k X : ℕ} [NeZero q] (hk : 1 ≤ k) (hX : 4 ≤ X)
    (χ : DirichletCharacter ℂ q) (β : ℝ) :
    ‖∑ p ∈ PSet X,
        ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) *
          χ (p : ZMod q) * phase β p‖ ≤
      (1 + 4 * Real.pi * (X : ℝ) * |β|) *
        (10 ^ 8 * Real.rpow ((2 * X : ℕ) : ℝ) (55 / 100 : ℝ) *
          (Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2) := by
  obtain ⟨G, hGan, hGexp, hGeq⟩ := stage2_gaussian_grossen_log_analytic hk χ
  set T : ℕ → ℂ := fun n => twistedHeckePrimeSum q k n χ
  set M : ℝ := 10 ^ 8 * Real.rpow ((2 * X : ℕ) : ℝ) (55 / 100 : ℝ) *
    (Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)
  have hT_bd : ∀ n : ℕ, n ≤ 2 * X → ‖T n‖ ≤ M := by
    intro n hn
    by_cases hn4 : n ≤ 4
    · rw [show T n = 0 from twistedHeckePrimeSum_eq_zero_of_lt_five χ hn4, norm_zero]
      exact hM_nn
    · have hn4' : 4 ≤ n := by omega
      have h1 := norm_twistedHeckePrimeSum_le hk hn4' χ hGan hGexp hGeq
      have hrp : Real.rpow (n : ℝ) (55 / 100 : ℝ) ≤ Real.rpow ((2 * X : ℕ) : ℝ) (55 / 100 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) (by norm_num)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hn1 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
      have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (k : ℝ) * (n : ℝ)) := by
        refine Real.log_nonneg ?_
        have hqk : (1 : ℝ) ≤ (q : ℝ) * (k : ℝ) := by nlinarith
        have hqkn : (4 : ℝ) ≤ (q : ℝ) * (k : ℝ) * (n : ℝ) := by nlinarith
        linarith
      have hlog_le : Real.log (2 * (q : ℝ) * (k : ℝ) * (n : ℝ)) ≤
          Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ)) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity))
      have hlog_sq : (Real.log (2 * (q : ℝ) * (k : ℝ) * (n : ℝ))) ^ 2 ≤
          (Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2 :=
        (sq_le_sq₀ hlog_nn (hlog_nn.trans hlog_le)).mpr hlog_le
      refine h1.trans ?_
      dsimp only [M]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hlog_sq
        (sq_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  -- Express `∑ p ∈ PSet X, ...` as `∑ n ∈ Icc 2 (2 * X), (T n - T (n - 1)) * phase β n`
  have hsum_eq : (∑ p ∈ PSet X,
      ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) *
        χ (p : ZMod q) * phase β p) =
      ∑ n ∈ Finset.Icc 2 (2 * X), (T n - T (n - 1)) * phase β n := by
    unfold PSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hdiff := twistedHeckePrimeSum_succ (q := q) (k := k) (n := n - 1) χ (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hdiff
    change (if n.Prime ∧ n % 4 = 1 then _ else 0) = (T n - T (n - 1)) * phase β n
    rw [hdiff]
    split_ifs <;> simp
  rw [hsum_eq, abel_sum_identity T (phase β) (twistedHeckePrimeSum_eq_zero_of_lt_five χ (by norm_num))
    (2 * X) (by omega)]
  have h1 : ‖T (2 * X) * phase β (2 * X)‖ ≤ M := by
    rw [norm_mul, norm_phase, mul_one]
    exact hT_bd (2 * X) le_rfl
  have h2 : ‖∑ n ∈ Finset.Icc 2 (2 * X - 1), T n * (phase β n - phase β (n + 1))‖ ≤
      (4 * Real.pi * (X : ℝ) * |β|) * M := by
    have hcard : ((Finset.Icc 2 (2 * X - 1)).card : ℝ) ≤ 2 * (X : ℝ) := by
      rw [Nat.card_Icc]
      have : 2 * X - 1 + 1 - 2 ≤ 2 * X := by omega
      exact_mod_cast this
    calc ‖∑ n ∈ Finset.Icc 2 (2 * X - 1), T n * (phase β n - phase β (n + 1))‖
        ≤ ∑ n ∈ Finset.Icc 2 (2 * X - 1), ‖T n * (phase β n - phase β (n + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 2 (2 * X - 1), (M * (2 * Real.pi * |β|)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          rw [norm_mul]
          exact mul_le_mul (hT_bd n (by omega)) (norm_phase_sub_succ_le β n) (norm_nonneg _) hM_nn
      _ = ((Finset.Icc 2 (2 * X - 1)).card : ℝ) * (M * (2 * Real.pi * |β|)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (X : ℝ)) * (M * (2 * Real.pi * |β|)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (4 * Real.pi * (X : ℝ) * |β|) * M := by ring
  calc ‖T (2 * X) * phase β (2 * X) +
        ∑ n ∈ Finset.Icc 2 (2 * X - 1), T n * (phase β n - phase β (n + 1))‖
      ≤ ‖T (2 * X) * phase β (2 * X)‖ +
        ‖∑ n ∈ Finset.Icc 2 (2 * X - 1), T n * (phase β n - phase β (n + 1))‖ := norm_add_le _ _
    _ ≤ M + (4 * Real.pi * (X : ℝ) * |β|) * M := add_le_add h1 h2
    _ = (1 + 4 * Real.pi * (X : ℝ) * |β|) * M := by ring

/-! ### Part 3: Dirichlet character orthogonality & Stage 3 Contract -/

private lemma addCharQ_eq_char_sum {q : ℕ} [NeZero q] (a : ℤ) {p : ℕ} (hcop : Nat.Coprime p q) :
    ((q.totient : ℕ) : ℂ) * addCharQ q ((a : ZMod q) * (p : ZMod q)) =
      ∑ χ : DirichletCharacter ℂ q,
        (∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹) *
          χ (p : ZMod q) := by
  have hsum : (∑ χ : DirichletCharacter ℂ q,
      (∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹) *
        χ (p : ZMod q)) =
      ∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) *
        (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)⁻¹ * χ (p : ZMod q)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hsum]
  have horth : ∀ u : (ZMod q)ˣ,
      (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)⁻¹ * χ (p : ZMod q)) =
        if (u : ZMod q) = (p : ZMod q) then ((q.totient : ℕ) : ℂ) else 0 :=
    fun u => DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (p : ZMod q)
  simp_rw [horth]
  let up : (ZMod q)ˣ := ((ZMod.isUnit_iff_coprime p q).mpr hcop).unit
  have hup_val : (up : ZMod q) = (p : ZMod q) := rfl
  have hsingle : ∀ u : (ZMod q)ˣ,
      addCharQ q ((a : ZMod q) * (u : ZMod q)) *
        (if (u : ZMod q) = (p : ZMod q) then ((q.totient : ℕ) : ℂ) else 0) =
      if u = up then ((q.totient : ℕ) : ℂ) * addCharQ q ((a : ZMod q) * (p : ZMod q)) else 0 := by
    intro u
    by_cases hu : u = up
    · subst hu; rw [ite_eq_left rfl, ite_eq_left hup_val, hup_val, mul_comm]
    · have hne : (u : ZMod q) ≠ (p : ZMod q) := fun heq => hu (Units.ext (heq.trans hup_val.symm))
      rw [ite_eq_right hu, ite_eq_right hne, mul_zero]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Elementary log bound: `Real.log u ≤ 20 * Real.rpow u (1 / 20 : ℝ)` for `u > 0`. -/
private lemma log_le_twenty_rpow {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 20 * Real.rpow u (1 / 20 : ℝ) := by
  have hpos : 0 < u ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hu _
  have h1 : Real.log (u ^ (1 / 20 : ℝ)) ≤ u ^ (1 / 20 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hu] at h1
  change 1 / 20 * Real.log u ≤ Real.rpow u (1 / 20 : ℝ) - 1 at h1
  linarith

/-- **Stage 3 Contract**: Small-denominator (`1 ≤ q ≤ X^(1/5)`) explicit bound on
`heckePrimeSum k X α` for all `1 ≤ k ≤ fourierCutoff X`. -/
theorem stage3_small_q_bound :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ X₃ : ℕ, 16 ≤ X₃ ∧
      ∀ (X : ℕ), X₃ ≤ X →
      ∀ (k : ℕ), 1 ≤ k → k ≤ fourierCutoff X →
      ∀ (α : ℝ) (q : ℕ) (a : ℤ),
        1 ≤ q → (q : ℝ) ≤ Real.rpow (X : ℝ) (1 / 5 : ℝ) →
        |α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * Real.rpow (X : ℝ) (4 / 5 : ℝ)) →
        ‖heckePrimeSum k X α‖ ≤ C₃ * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
  refine ⟨10 ^ 16, by positivity, 64, by norm_num, fun X hX k hk hk_le α q a hq hq_le hβ_le => ?_⟩
  have : NeZero q := ⟨by omega⟩
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hα_eq : α = β + (a : ℝ) / (q : ℝ) := by dsimp only [β]; ring
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX4 : 4 ≤ X := by omega
  have hX16 : (64 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [heckePrimeSum_eq_cos_sum]
  change ‖∑ p ∈ PSet X,
    ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖ ≤ _
  let P_cop := (PSet X).filter (fun p => Nat.Coprime p q)
  let P_bad := (PSet X).filter (fun p => ¬ Nat.Coprime p q)
  have hsplit_cop : (∑ p ∈ PSet X,
      ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p) =
      (∑ p ∈ P_cop, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p) +
      (∑ p ∈ P_bad, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p) :=
    (Finset.sum_filter_add_sum_filter_not (PSet X) (fun p => Nat.Coprime p q) _).symm
  -- Bound non-coprime terms: every prime `p` with `¬ Nat.Coprime p q` divides `q`, so `p ≤ q`
  have hbad_bd : ‖∑ p ∈ P_bad,
      ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖ ≤
      (q : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    have hsub : P_bad ⊆ Finset.Icc 1 q := by
      intro p hp
      simp only [P_bad, PSet, Finset.mem_filter, Finset.mem_Icc] at hp
      have hdvd : p ∣ q := hp.1.2.1.dvd_iff_not_coprime.mpr hp.2
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_dvd (by omega) hdvd⟩
    have hcard : (P_bad.card : ℝ) ≤ (q : ℝ) := by
      have : P_bad.card ≤ q := (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast this
    calc ‖∑ p ∈ P_bad, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖
        ≤ ∑ p ∈ P_bad, ‖((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_bad, Real.log ((2 * X : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [P_bad, PSet, Finset.mem_filter, Finset.mem_Icc] at hp
          rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
          have hlog_le : Real.log (p : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp.1.1.2)
          rw [abs_of_nonneg hlog_nn]
          calc Real.log (p : ℝ) * |Real.cos (8 * (k : ℝ) * primeAngle p)|
              ≤ Real.log (p : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hlog_nn
            _ = Real.log (p : ℝ) := mul_one _
            _ ≤ Real.log ((2 * X : ℕ) : ℝ) := hlog_le
      _ = (P_bad.card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X)))
  -- Expand coprime sum via `addCharQ_eq_char_sum`
  have hφ_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have hφ_ne : ((q.totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hφ_pos.ne'
  set M_abel : ℝ := (1 + 4 * Real.pi * (X : ℝ) * |β|) *
    (10 ^ 8 * Real.rpow ((2 * X : ℕ) : ℝ) (55 / 100 : ℝ) *
      (Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2)
  have hcop_id : ((q.totient : ℕ) : ℂ) *
      (∑ p ∈ P_cop, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p) =
      ∑ χ : DirichletCharacter ℂ q,
        (∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹) *
        (∑ p ∈ PSet X, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) *
          χ (p : ZMod q) * phase β p) := by
    rw [Finset.mul_sum]
    have hstep1 : ∀ p ∈ P_cop,
        ((q.totient : ℕ) : ℂ) * (((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p) =
        ∑ χ : DirichletCharacter ℂ q,
          (∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹) *
          (((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * χ (p : ZMod q) * phase β p) := by
      intro p hp
      have hcop_p : Nat.Coprime p q := (Finset.mem_filter.mp hp).2
      have hph : phase α p = phase β p * addCharQ q ((a : ZMod q) * (p : ZMod q)) := by
        rw [hα_eq, ← phase_rat_eq_addCharQ q a p]
        unfold phase
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hph, show ((q.totient : ℕ) : ℂ) *
            (((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) *
              (phase β p * addCharQ q ((a : ZMod q) * (p : ZMod q)))) =
          (((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase β p) *
            (((q.totient : ℕ) : ℂ) * addCharQ q ((a : ZMod q) * (p : ZMod q))) by ring,
        addCharQ_eq_char_sum a hcop_p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.mul_sum]
    refine congrArg ((∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹) * ·) ?_
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    have hnc : ¬ Nat.Coprime p q := fun hc => hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
    have hnu : ¬ IsUnit (p : ZMod q) := fun hu => hnc ((ZMod.isUnit_iff_coprime p q).mp hu)
    rw [MulChar.map_nonunit χ hnu, mul_zero, zero_mul]
  have hcop_bd : ‖∑ p ∈ P_cop,
      ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖ ≤
      (q : ℝ) * M_abel := by
    have hG_bd : ∀ χ : DirichletCharacter ℂ q,
        ‖∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹‖ ≤ (q.totient : ℝ) := by
      intro χ
      calc ‖∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹‖
          ≤ ∑ u : (ZMod q)ˣ, ‖addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _u : (ZMod q)ˣ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [norm_mul, norm_addCharQ, one_mul]
            have hinv : (u : ZMod q)⁻¹ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
              have hmul : (u : ZMod q) * (u : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ u.isUnit
              calc (u : ZMod q)⁻¹ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by
                      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
                _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hmul, mul_one]
            have hpow1 : (χ (u : ZMod q)⁻¹) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
              rw [hinv, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
            have hnp : ‖χ (u : ZMod q)⁻¹‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by
              rw [← norm_pow, hpow1, norm_one]
            by_contra hgt
            push Not at hgt
            have h1 : 1 < ‖χ (u : ZMod q)⁻¹‖ ^ (Fintype.card (ZMod q)ˣ) :=
              one_lt_pow₀ hgt Fintype.card_pos.ne'
            linarith
        _ = (Fintype.card (ZMod q)ˣ : ℝ) := by simp
        _ = (q.totient : ℝ) := by rw [ZMod.card_units_eq_totient]
    have hcard_chi : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = (q.totient : ℝ) := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    have hmul_bd : (q.totient : ℝ) * ‖∑ p ∈ P_cop,
        ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖ ≤
        (q.totient : ℝ) * ((q.totient : ℝ) * M_abel) := by
      have h1 : (q.totient : ℝ) * ‖∑ p ∈ P_cop,
          ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖ =
          ‖((q.totient : ℕ) : ℂ) * ∑ p ∈ P_cop,
            ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [h1, hcop_id]
      calc ‖∑ χ : DirichletCharacter ℂ q,
              (∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹) *
              (∑ p ∈ PSet X, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) *
                χ (p : ZMod q) * phase β p)‖
          ≤ ∑ χ : DirichletCharacter ℂ q,
              ‖(∑ u : (ZMod q)ˣ, addCharQ q ((a : ZMod q) * (u : ZMod q)) * χ (u : ZMod q)⁻¹) *
              (∑ p ∈ PSet X, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) *
                χ (p : ZMod q) * phase β p)‖ := norm_sum_le _ _
        _ ≤ ∑ _χ : DirichletCharacter ℂ q, ((q.totient : ℝ) * M_abel) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hG_bd χ) (norm_abel_twistedHecke_le hk hX4 χ β) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) * ((q.totient : ℝ) * M_abel) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (q.totient : ℝ) * ((q.totient : ℝ) * M_abel) := by rw [hcard_chi]
    have hφ_posR : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφ_pos
    have hφ_le_q : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hM_nn : 0 ≤ M_abel := by
      dsimp only [M_abel]
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _))
    have hstep := le_of_mul_le_mul_left hmul_bd hφ_posR
    exact hstep.trans (mul_le_mul_of_nonneg_right hφ_le_q hM_nn)
  -- Switch `Real.rpow a b` to `a ^ b` form for smooth `positivity` / `Real.rpow_*` rewrites
  have hrpow_eq : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
  simp_rw [hrpow_eq] at hq_le hβ_le ⊢
  -- Final numeric assembly: `q * M_abel + q * log (2*X) ≤ 10^16 * X^(49/50)`
  have hq_abel : (q : ℝ) * (1 + 4 * Real.pi * (X : ℝ) * |β|) ≤ 30 * (X : ℝ) ^ (1 / 5 : ℝ) := by
    have hqβ : (q : ℝ) * |β| ≤ 2 / (X : ℝ) ^ (4 / 5 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hβ_le hq_pos.le
      calc (q : ℝ) * |β| ≤ (q : ℝ) * (2 / ((q : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ))) := h1
        _ = 2 / (X : ℝ) ^ (4 / 5 : ℝ) := by field_simp [hq_pos.ne']
    have hX_div : (X : ℝ) / (X : ℝ) ^ (4 / 5 : ℝ) = (X : ℝ) ^ (1 / 5 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_sub hX_pos]
      norm_num
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hterm2 : 4 * Real.pi * (X : ℝ) * ((q : ℝ) * |β|) ≤ 28 * (X : ℝ) ^ (1 / 5 : ℝ) := by
      calc 4 * Real.pi * (X : ℝ) * ((q : ℝ) * |β|)
          ≤ 4 * Real.pi * (X : ℝ) * (2 / (X : ℝ) ^ (4 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hqβ (by positivity)
        _ = (8 * Real.pi) * ((X : ℝ) / (X : ℝ) ^ (4 / 5 : ℝ)) := by ring
        _ = (8 * Real.pi) * (X : ℝ) ^ (1 / 5 : ℝ) := by rw [hX_div]
        _ ≤ 28 * (X : ℝ) ^ (1 / 5 : ℝ) := by
            have : 0 ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by positivity
            nlinarith
    calc (q : ℝ) * (1 + 4 * Real.pi * (X : ℝ) * |β|)
        = (q : ℝ) + 4 * Real.pi * (X : ℝ) * ((q : ℝ) * |β|) := by ring
      _ ≤ (X : ℝ) ^ (1 / 5 : ℝ) + 28 * (X : ℝ) ^ (1 / 5 : ℝ) := add_le_add hq_le hterm2
      _ ≤ 30 * (X : ℝ) ^ (1 / 5 : ℝ) := by
          have : 0 ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by positivity
          linarith
  have hk_le_X : (k : ℝ) ≤ (X : ℝ) := by
    have h1 : (k : ℝ) ≤ (fourierCutoff X : ℝ) := by exact_mod_cast hk_le
    have h2 : (fourierCutoff X : ℝ) ≤ (X : ℝ) ^ (1 / 25 : ℝ) := by
      unfold fourierCutoff
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h3 : (X : ℝ) ^ (1 / 25 : ℝ) ≤ (X : ℝ) := by
      calc (X : ℝ) ^ (1 / 25 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    linarith
  have hq_le_X : (q : ℝ) ≤ (X : ℝ) := by
    calc (q : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := hq_le
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hlog_arg : 2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ (4 : ℕ) := by
    have h2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
    rw [h2X]
    have hqk : (q : ℝ) * (k : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      rw [sq]; exact mul_le_mul hq_le_X hk_le_X (by positivity) (by positivity)
    have h4X : 4 * (X : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by nlinarith
    calc 2 * (q : ℝ) * (k : ℝ) * (2 * (X : ℝ))
        = ((q : ℝ) * (k : ℝ)) * (4 * (X : ℝ)) := by ring
      _ ≤ (X : ℝ) ^ (2 : ℕ) * (X : ℝ) ^ (2 : ℕ) := mul_le_mul hqk h4X (by positivity) (by positivity)
      _ = (X : ℝ) ^ (4 : ℕ) := by ring
  have hlog_bd : Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ)) ≤
      80 * (X : ℝ) ^ (1 / 20 : ℝ) := by
    calc Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))
        ≤ Real.log ((X : ℝ) ^ (4 : ℕ)) := Real.log_le_log (by positivity) hlog_arg
      _ = 4 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (20 * (X : ℝ) ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left (log_le_twenty_rpow hX_pos) (by norm_num)
      _ = 80 * (X : ℝ) ^ (1 / 20 : ℝ) := by ring
  have h2X55 : ((2 * X : ℕ) : ℝ) ^ (55 / 100 : ℝ) ≤ 2 * (X : ℝ) ^ (55 / 100 : ℝ) := by
    have h2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
    rw [h2X, Real.mul_rpow (by norm_num) hX_pos.le]
    have h2 : (2 : ℝ) ^ (55 / 100 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (55 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hX_pow_comb : (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (55 / 100 : ℝ) *
      ((X : ℝ) ^ (1 / 20 : ℝ)) ^ 2 ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by
    have hsq : ((X : ℝ) ^ (1 / 20 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 10 : ℝ) := by
      rw [sq, ← Real.rpow_add hX_pos]; norm_num
    rw [hsq, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog_sq_bd : (Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2 ≤
      6400 * ((X : ℝ) ^ (1 / 20 : ℝ)) ^ 2 := by
    have hnn : 0 ≤ Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h12 : (1 : ℝ) ≤ (q : ℝ) * (k : ℝ) := by nlinarith
      have h2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [h2X]; nlinarith
    have := (sq_le_sq₀ hnn (by positivity)).mpr hlog_bd
    linarith [show (80 * (X : ℝ) ^ (1 / 20 : ℝ)) ^ 2 =
      6400 * ((X : ℝ) ^ (1 / 20 : ℝ)) ^ 2 by ring]
  have hcop_final : (q : ℝ) * M_abel ≤ 4 * 10 ^ 13 * (X : ℝ) ^ (49 / 50 : ℝ) := by
    dsimp only [M_abel]
    simp_rw [hrpow_eq]
    calc (q : ℝ) * ((1 + 4 * Real.pi * (X : ℝ) * |β|) *
            (10 ^ 8 * ((2 * X : ℕ) : ℝ) ^ (55 / 100 : ℝ) *
              (Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2))
        = ((q : ℝ) * (1 + 4 * Real.pi * (X : ℝ) * |β|)) *
          (10 ^ 8 * ((2 * X : ℕ) : ℝ) ^ (55 / 100 : ℝ) *
            (Real.log (2 * (q : ℝ) * (k : ℝ) * ((2 * X : ℕ) : ℝ))) ^ 2) := by ring
      _ ≤ (30 * (X : ℝ) ^ (1 / 5 : ℝ)) *
          (10 ^ 8 * (2 * (X : ℝ) ^ (55 / 100 : ℝ)) *
            (6400 * ((X : ℝ) ^ (1 / 20 : ℝ)) ^ 2)) := by
          refine mul_le_mul hq_abel ?_ (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2X55 (by positivity)) hlog_sq_bd
            (sq_nonneg _) (by positivity)
      _ = 384000 * 10 ^ 8 * ((X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (55 / 100 : ℝ) *
            ((X : ℝ) ^ (1 / 20 : ℝ)) ^ 2) := by ring
      _ ≤ 384000 * 10 ^ 8 * (X : ℝ) ^ (49 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left hX_pow_comb (by positivity)
      _ ≤ 4 * 10 ^ 13 * (X : ℝ) ^ (49 / 50 : ℝ) := by
          have : 0 ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by positivity
          nlinarith
  have hbad_final : (q : ℝ) * Real.log ((2 * X : ℕ) : ℝ) ≤ 40 * (X : ℝ) ^ (49 / 50 : ℝ) := by
    have h2X_le : ((2 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [this]; nlinarith
    have hlog2X : Real.log ((2 * X : ℕ) : ℝ) ≤ 40 * (X : ℝ) ^ (1 / 20 : ℝ) := by
      calc Real.log ((2 * X : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by positivity) h2X_le
        _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (20 * (X : ℝ) ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left (log_le_twenty_rpow hX_pos) (by norm_num)
        _ = 40 * (X : ℝ) ^ (1 / 20 : ℝ) := by ring
    have hpow2 : (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) ≤
        (X : ℝ) ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (q : ℝ) * Real.log ((2 * X : ℕ) : ℝ)
        ≤ (X : ℝ) ^ (1 / 5 : ℝ) * (40 * (X : ℝ) ^ (1 / 20 : ℝ)) :=
          mul_le_mul hq_le hlog2X (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))) (by positivity)
      _ = 40 * ((X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)) := by ring
      _ ≤ 40 * (X : ℝ) ^ (49 / 50 : ℝ) := mul_le_mul_of_nonneg_left hpow2 (by norm_num)
  rw [hsplit_cop]
  have htri := norm_add_le
    (∑ p ∈ P_cop, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p)
    (∑ p ∈ P_bad, ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p)
  have hX49_nn : 0 ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by positivity
  nlinarith

end

end GaussianNormMinor
