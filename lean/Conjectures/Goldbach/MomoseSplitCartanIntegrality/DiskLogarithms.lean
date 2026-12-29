import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DivisionTheorem

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DiskLogarithms in the Goldbach archive (Apache-2.0).

section DiskLogBound

/-! Weighted bounds for formal Laurent series. A product coefficient is a finite
Hahn convolution, so a bound at the chosen radius suffices on both factors. -/

noncomputable section

open scoped LaurentSeries PowerSeries

namespace DiskLog

variable {K : Type*} [NormedField K] {ρ A B : ℝ} {x y : K⸨X⸩}

structure Bound (ρ : ℝ) (x : K⸨X⸩) (B : ℝ) : Prop where
  pos : 0 < ρ
  le : ∀ j : ℤ, ‖x.coeff j‖ * ρ ^ j ≤ B

theorem Bound.constant (hx : Bound ρ x B) : ‖x.coeff 0‖ ≤ B := by
  simpa only [zpow_zero, mul_one] using hx.le 0

theorem Bound.nonneg (hx : Bound ρ x B) : 0 ≤ B :=
  (norm_nonneg _).trans hx.constant

theorem Bound.mono (hx : Bound ρ x A) (h : A ≤ B) : Bound ρ x B :=
  ⟨hx.pos, fun j => (hx.le j).trans h⟩

theorem Bound.coeff_le (hx : Bound ρ x B) (j : ℤ) : ‖x.coeff j‖ ≤ B / ρ ^ j :=
  (le_div_iff₀ (zpow_pos hx.pos j)).mpr (hx.le j)

theorem Bound.single (hρ : 0 < ρ) (j : ℤ) (c : K) :
    Bound ρ (HahnSeries.single j c) (‖c‖ * ρ ^ j) := by
  refine ⟨hρ, fun i => ?_⟩
  by_cases h : i = j
  · rw [h, HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne h, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (zpow_pos hρ j).le

theorem Bound.one (hρ : 0 < ρ) : Bound ρ (1 : K⸨X⸩) 1 := by
  simpa only [HahnSeries.single_zero_one, norm_one, zpow_zero, mul_one] using
    Bound.single hρ 0 (1 : K)

theorem Bound.of_powerSeries (hρ : 0 < ρ) {F : K⟦X⟧}
    (hF : ∀ n : ℕ, ‖PowerSeries.coeff n F‖ * ρ ^ n ≤ B) : Bound ρ (F : K⸨X⸩) B := by
  refine ⟨hρ, fun j => ?_⟩
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    rw [LaurentSeries.coeff_coe_powerSeries, zpow_natCast]
    exact hF j
  · rw [PowerSeries.coeff_coe, if_pos (lt_of_not_ge hj), norm_zero, zero_mul]
    exact (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le 0)).trans (hF 0)

theorem Bound.differential [CharZero K] (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {a : ℕ → K} (ha : ∀ n, ‖a n‖ ≤ B) :
    Bound ρ (PrincipalPart.differential a) B := by
  refine Bound.of_powerSeries (F := PowerSeries.mk a) hρ fun n => ?_
  rw [PowerSeries.coeff_mk]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ.le hρ₁)).trans (ha n)

theorem Bound.smul (hx : Bound ρ x B) (c : K) : Bound ρ (c • x) (‖c‖ * B) := by
  refine ⟨hx.pos, fun j => ?_⟩
  rw [HahnSeries.coeff_smul, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.le j) (norm_nonneg c)

variable [IsUltrametricDist K]

theorem Bound.add (hx : Bound ρ x A) (hy : Bound ρ y B) : Bound ρ (x + y) (max A B) := by
  refine ⟨hx.pos, fun j => ?_⟩
  rw [HahnSeries.coeff_add, ← le_div_iff₀ (zpow_pos hx.pos j)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hx.mono (le_max_left A B)).coeff_le j) ((hy.mono (le_max_right A B)).coeff_le j))

theorem Bound.sum {ι : Type*} {s : Finset ι} {g : ι → K⸨X⸩}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Bound ρ (g i) B) :
    Bound ρ (∑ i ∈ s, g i) B := by
  refine ⟨hρ, fun j => ?_⟩
  rw [HahnSeries.coeff_sum, ← le_div_iff₀ (zpow_pos hρ j)]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg hB (zpow_pos hρ j).le) (fun i hi => (hg i hi).coeff_le j)

theorem Bound.mul (hx : Bound ρ x A) (hy : Bound ρ y B) : Bound ρ (x * y) (A * B) := by
  refine ⟨hx.pos, fun j => ?_⟩
  rw [HahnSeries.coeff_mul, ← le_div_iff₀ (zpow_pos hx.pos j)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hx.nonneg hy.nonneg) (zpow_pos hx.pos j).le) fun uv huv => ?_
  have hsum : uv.1 + uv.2 = j := (Finset.mem_antidiagonal.mp huv).2.2
  rw [le_div_iff₀ (zpow_pos hx.pos j), norm_mul, ← hsum, zpow_add₀ hx.pos.ne', mul_mul_mul_comm]
  exact mul_le_mul (hx.le _) (hy.le _) (mul_nonneg (norm_nonneg _) (zpow_pos hx.pos _).le) hx.nonneg

theorem Bound.pow (hx : Bound ρ x A) (n : ℕ) : Bound ρ (x ^ n) (A ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Bound.one hx.pos
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

end DiskLog

end
end DiskLogBound

section DiskLogBinomial

/-! Normalized powers and their binomial coefficients. The only p-adic denominator
in the term of degree i+1 is i+1, uniformly in the exponent p^r. -/

noncomputable section

open Filter Topology

namespace DiskLog

section Algebra

variable (K : Type*) [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra K A]

theorem choose_succ {N : ℕ} (hN : N ≠ 0) (i : ℕ) :
    (N.choose (i + 1) : K) = (N : K) * ((N - 1).choose i : K) / ((i : K) + 1) := by
  have hn : N * (N - 1).choose i = N.choose (i + 1) * (i + 1) := by
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)] using
      Nat.add_one_mul_choose_eq (N - 1) i
  have hi : (i : K) + 1 ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  apply (eq_div_iff hi).mpr
  simpa only [Nat.cast_mul, Nat.cast_add_one] using congrArg (Nat.cast : ℕ → K) hn.symm

def scaled (N : ℕ) (x : A) : A := (N : K)⁻¹ • (x ^ N - 1)

theorem scaled_expand {N : ℕ} (hN : N ≠ 0) (y : A) :
    scaled K N (y + 1) =
      ∑ i ∈ Finset.range N, (((N - 1).choose i : K) / ((i : K) + 1)) • y ^ (i + 1) := by
  rw [scaled, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, add_sub_cancel_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (y ^ (i + 1)), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K,
    choose_succ K hN, mul_div_assoc, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN)]

theorem scaled_mul {N : ℕ} (hN : N ≠ 0) (x y : A) :
    scaled K N (x * y) = scaled K N x + scaled K N y +
      (N : K) • (scaled K N x * scaled K N y) := by
  have hy : (N : K) • scaled K N y = y ^ N - 1 :=
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN) _
  rw [← mul_smul_comm, hy]
  unfold scaled
  rw [mul_pow, smul_mul_assoc, ← smul_add, ← smul_add]
  exact congrArg ((N : K)⁻¹ • ·) (by ring)

end Algebra

variable {p : ℕ} [hp : Fact p.Prime]

theorem tendsto_exponent (p : ℕ) [Fact p.Prime] :
    Tendsto (fun r : ℕ => ((p ^ r : ℕ) : ℂ_[p])) atTop (𝓝 0) := by
  simp only [Nat.cast_pow]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (YapNorm.norm_prime_lt_one p)

/-- Pascal recursion avoids any lower bound on r relative to i. -/
theorem tendsto_choose (p : ℕ) [hp : Fact p.Prime] (i : ℕ) :
    Tendsto (fun r : ℕ => ((p ^ r - 1).choose i : ℂ_[p])) atTop (𝓝 ((-1 : ℂ_[p]) ^ i)) := by
  induction i with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero]
    exact tendsto_const_nhds
  | succ i ih =>
    have ht := (((tendsto_exponent p).mul ih).div_const ((i : ℂ_[p]) + 1)).sub ih
    rw [zero_mul, zero_div, zero_sub, ← mul_neg_one, ← pow_succ] at ht
    refine ht.congr' (Eventually.of_forall fun r => ?_)
    have hn := pow_ne_zero r hp.out.ne_zero
    have he : (p ^ r).choose (i + 1) =
        (p ^ r - 1).choose i + (p ^ r - 1).choose (i + 1) := by
      simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)] using
        Nat.choose_succ_succ' (p ^ r - 1) i
    rw [← choose_succ ℂ_[p] hn, he, Nat.cast_add, add_sub_cancel_left]

theorem norm_weight_le (N i : ℕ) :
    ‖((N - 1).choose i : ℂ_[p]) / ((i : ℂ_[p]) + 1)‖ ≤ ((i + 1 : ℕ) : ℝ) := by
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans (ColemanLog.norm_inv_succ_le i)

end DiskLog

end
end DiskLogBinomial

section DiskLogLimit

/-! Additivity of the logarithm after testing the constant coefficient.
There is no infinite Laurent product or completed Laurent series ring in this argument. -/

noncomputable section

open Filter Topology
open scoped LaurentSeries PowerSeries

namespace DiskLog

variable {p : ℕ} [hp : Fact p.Prime] {ρ e B : ℝ}
variable {D x y : ℂ_[p]⸨X⸩} {u v : ℂ_[p]}

def test (D : ℂ_[p]⸨X⸩) : ℂ_[p]⸨X⸩ →ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := (f * D).coeff 0
  map_add' f g := by rw [add_mul, HahnSeries.coeff_add]
  map_smul' c f := by
    rw [← HahnSeries.single_zero_mul_eq_smul, mul_assoc, HahnSeries.coeff_single_zero_mul,
      RingHom.id_apply, smul_eq_mul]

theorem test_apply (D f : ℂ_[p]⸨X⸩) : test D f = (f * D).coeff 0 := rfl

/-- The generic algebra formulas use the algebra induced by power series. Convert
that scalar action to the coefficientwise Hahn action used by Bound and test. -/
theorem scaled_laurent (N : ℕ) (f : ℂ_[p]⸨X⸩) :
    scaled ℂ_[p] N f = (N : ℂ_[p])⁻¹ • (f ^ N - 1) := by
  unfold scaled
  rw [Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem scaled_expand_laurent {N : ℕ} (hN : N ≠ 0) (f : ℂ_[p]⸨X⸩) :
    scaled ℂ_[p] N (f + 1) =
      ∑ i ∈ Finset.range N, (((N - 1).choose i : ℂ_[p]) / ((i : ℂ_[p]) + 1)) •
        f ^ (i + 1) := by
  rw [scaled_expand ℂ_[p] hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem scaled_mul_laurent {N : ℕ} (hN : N ≠ 0) (f g : ℂ_[p]⸨X⸩) :
    scaled ℂ_[p] N (f * g) = scaled ℂ_[p] N f + scaled ℂ_[p] N g +
      (N : ℂ_[p]) • (scaled ℂ_[p] N f * scaled ℂ_[p] N g) := by
  rw [scaled_mul ℂ_[p] hN, Algebra.smul_def, LaurentSeries.algebraMap_apply,
    HahnSeries.C_mul_eq_smul]

theorem scaled_bounded (hx : Bound ρ (x - 1) e) (he : e < 1) :
    ∃ C : ℝ, ∀ r : ℕ, Bound ρ (scaled ℂ_[p] (p ^ r) x) C := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * e ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖e‖ < 1 by rwa [Real.norm_of_nonneg hx.nonneg])
  obtain ⟨C, hC⟩ := hs.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  have hle (n : ℕ) : (n : ℝ) * e ^ n ≤ C := hC ⟨n, rfl⟩
  have hn : 0 ≤ C := by simpa only [Nat.cast_zero, zero_mul] using hle 0
  refine ⟨C, fun r => ?_⟩
  have h := scaled_expand_laurent (pow_ne_zero r hp.out.ne_zero) (x - 1)
  rw [sub_add_cancel] at h
  rw [h]
  refine Bound.sum hx.pos hn fun i _ => ?_
  refine ((hx.pow (i + 1)).smul _).mono ?_
  exact (mul_le_mul_of_nonneg_right (norm_weight_le (p := p) (p ^ r) i)
    (pow_nonneg hx.nonneg _)).trans (hle (i + 1))

/-- Only the scalar obtained by testing is required to converge. -/
structure HasLog (ρ : ℝ) (D x : ℂ_[p]⸨X⸩) (u : ℂ_[p]) : Prop where
  bounded : ∃ C : ℝ, ∀ r : ℕ, Bound ρ (scaled ℂ_[p] (p ^ r) x) C
  limit : Tendsto (fun r : ℕ => test D (scaled ℂ_[p] (p ^ r) x)) atTop (𝓝 u)

theorem HasLog.mul (hx : HasLog ρ D x u) (hy : HasLog ρ D y v) (hD : Bound ρ D B) :
    HasLog ρ D (x * y) (u + v) := by
  obtain ⟨A, ha⟩ := hx.bounded
  obtain ⟨C, hc⟩ := hy.bounded
  let cross := fun r : ℕ => ((p ^ r : ℕ) : ℂ_[p]) •
    (scaled ℂ_[p] (p ^ r) x * scaled ℂ_[p] (p ^ r) y)
  have hb (r : ℕ) : Bound ρ (cross r) (‖((p ^ r : ℕ) : ℂ_[p])‖ * (A * C)) :=
    ((ha r).mul (hc r)).smul _
  have hlim : Tendsto (fun r => test D (cross r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r => ((hb r).mul hD).constant) ?_
    simpa only [norm_zero, zero_mul] using
      (((tendsto_exponent p).norm.mul_const (A * C)).mul_const B)
  constructor
  · refine ⟨max (max A C) (A * C), fun r => ?_⟩
    rw [scaled_mul_laurent (pow_ne_zero r hp.out.ne_zero)]
    have hbound := (hb r).mono (mul_le_of_le_one_left
      (mul_nonneg (ha r).nonneg (hc r).nonneg) (IsUltrametricDist.norm_natCast_le_one _ _))
    exact ((ha r).add (hc r)).add hbound
  · have ht := (hx.limit.add hy.limit).add hlim
    rw [add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun r => ?_)
    simp only [cross, scaled_mul_laurent (pow_ne_zero r hp.out.ne_zero), map_add]

theorem test_regular {a : ℕ → ℂ_[p]} (ha : a 0 = 0) (F : ℂ_[p]⟦X⟧) :
    test (PrincipalPart.differential a) (F : ℂ_[p]⸨X⸩) = 0 := by
  change ((F : ℂ_[p]⸨X⸩) * ((PowerSeries.mk a : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩)).coeff (↑(0 : ℕ)) = 0
  rw [← PowerSeries.coe_mul, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.mk a),
    PowerSeries.coeff_mk, ha, mul_zero]

theorem HasLog.regular {a : ℕ → ℂ_[p]} (ha : a 0 = 0) (hρ : 0 < ρ)
    {F : ℂ_[p]⟦X⟧} (hF : ∀ n : ℕ, ‖PowerSeries.coeff n (F - 1)‖ * ρ ^ n ≤ e)
    (he : e < 1) : HasLog ρ (PrincipalPart.differential a) (F : ℂ_[p]⸨X⸩) 0 := by
  have hb := Bound.of_powerSeries hρ hF
  rw [PowerSeries.coe_sub, PowerSeries.coe_one] at hb
  refine ⟨scaled_bounded hb he, tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)⟩
  have hpw : (F : ℂ_[p]⸨X⸩) ^ (p ^ r) - 1 =
      ((F ^ (p ^ r) - 1 : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) := by
    simpa only [PowerSeries.coe_sub, PowerSeries.coe_one] using
      congrArg (fun t : ℂ_[p]⸨X⸩ => t - 1) (PowerSeries.coe_pow F (p ^ r)).symm
  change 0 = test (PrincipalPart.differential a) (scaled ℂ_[p] (p ^ r) (F : ℂ_[p]⸨X⸩))
  rw [scaled_laurent, hpw, map_smul, test_regular ha, smul_zero]

theorem HasLog.eq_zero (hx : HasLog ρ D x u) (h : ∀ n : ℕ, (x ^ n * D).coeff 0 = 0) :
    u = 0 := by
  refine tendsto_nhds_unique hx.limit (tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_))
  have h1 : test D 1 = 0 := by simpa only [pow_zero, test_apply] using h 0
  change 0 = test D (scaled ℂ_[p] (p ^ r) x)
  rw [scaled_laurent, map_smul, map_sub, h1, test_apply, h, sub_zero, smul_zero]

end DiskLog

end
end DiskLogLimit

section DiskLogFactor

/-! The negative Laurent factor 1-z/T contributes the negative of the primitive at z. -/

noncomputable section

open Filter Topology
open scoped LaurentSeries PowerSeries

namespace DiskLog

variable {p : ℕ} [hp : Fact p.Prime] {ρ B : ℝ} {a : ℕ → ℂ_[p]} {z : ℂ_[p]}

def factor (z : ℂ_[p]) : ℂ_[p]⸨X⸩ := 1 - HahnSeries.single (-1 : ℤ) z

theorem factor_eq (z : ℂ_[p]) :
    factor z = HahnSeries.single (-1 : ℤ) (-z) + 1 := by
  rw [factor, HahnSeries.single_neg, sub_eq_add_neg, add_comm]

theorem factor_bound (hρ : 0 < ρ) (z : ℂ_[p]) :
    Bound ρ (factor z - 1) (‖z‖ / ρ) := by
  rw [factor_eq, add_sub_cancel_right]
  simpa only [norm_neg, zpow_neg, zpow_one, div_eq_mul_inv] using
    Bound.single hρ (-1 : ℤ) (-z)

theorem test_single_pow (a : ℕ → ℂ_[p]) (w : ℂ_[p]) (n : ℕ) :
    test (PrincipalPart.differential a) (HahnSeries.single (-1 : ℤ) w ^ n) =
      w ^ n * a n := by
  rw [test_apply, HahnSeries.single_pow, HahnSeries.coeff_single_mul, zero_sub,
    nsmul_eq_mul, mul_neg_one, neg_neg, PrincipalPart.differential_coeff]

def twist (a : ℕ → ℂ_[p]) (N i : ℕ) : ℂ_[p] :=
  ((N - 1).choose i : ℂ_[p]) * a (i + 1)

/-- A finite binomial sum written as a primitive. All terms of index ≥ N vanish. -/
theorem test_scaled_factor (a : ℕ → ℂ_[p]) (z : ℂ_[p]) {N : ℕ} (hN : N ≠ 0) :
    test (PrincipalPart.differential a) (scaled ℂ_[p] N (factor z)) =
      ColemanLog.primitive (twist a N) (-z) := by
  rw [factor_eq, scaled_expand_laurent hN, map_sum, ColemanLog.primitive,
    tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, test_single_pow, smul_eq_mul, ColemanLog.term, twist]
    simp only [div_eq_mul_inv]
    ac_rfl
  · intro i hi
    have hlt : N - 1 < i := by
      rw [Finset.mem_range] at hi
      omega
    rw [ColemanLog.term, twist, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      zero_mul, zero_mul, zero_div]

theorem twist_bound (ha : ∀ i, ‖a i‖ ≤ B) (N i : ℕ) : ‖twist a N i‖ ≤ B := by
  rw [twist, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans (ha (i + 1))

theorem primitive_neg_twist (a : ℕ → ℂ_[p]) (z : ℂ_[p]) :
    ColemanLog.primitive (fun i => (-1 : ℂ_[p]) ^ i * a (i + 1)) (-z) =
      -ColemanLog.primitive (fun i => a (i + 1)) z := by
  rw [ColemanLog.primitive, ColemanLog.primitive, ← tsum_neg]
  refine tsum_congr fun i => ?_
  have hs : (-1 : ℂ_[p]) ^ i * (-1 : ℂ_[p]) ^ (i + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [ColemanLog.term, ColemanLog.term, ← neg_one_mul z, mul_pow, mul_mul_mul_comm,
    hs, neg_one_mul, neg_div]

theorem HasLog.factor_log (ha : ∀ i, ‖a i‖ ≤ B) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hz : ‖z‖ < ρ) :
    HasLog ρ (PrincipalPart.differential a) (factor z)
      (-ColemanLog.primitive (fun i => a (i + 1)) z) := by
  refine ⟨scaled_bounded (factor_bound hρ z) ((div_lt_one hρ).mpr hz), ?_⟩
  have ht := ColemanLog.tendsto_primitive
    (A := fun r => twist a (p ^ r)) (a := fun i => (-1 : ℂ_[p]) ^ i * a (i + 1))
    (fun r => twist_bound ha (p ^ r)) (fun i => (tendsto_choose p i).mul_const (a (i + 1)))
    (show ‖-z‖ < 1 by rw [norm_neg]; exact hz.trans_le hρ₁)
  rw [primitive_neg_twist] at ht
  exact ht.congr' (Eventually.of_forall fun r =>
    (test_scaled_factor a z (pow_ne_zero r hp.out.ne_zero)).symm)

end DiskLog

end
end DiskLogFactor

section DiskLog

/-! One-sided form of ArithmeticForms §7.1. The inputs are a formal Laurent
factorization and the constant-term identities for its powers. -/

noncomputable section

open scoped LaurentSeries PowerSeries

namespace DiskLog

variable {p : ℕ} [Fact p.Prime] {ρ e B : ℝ} {a : ℕ → ℂ_[p]}
variable {F : ℂ_[p]⟦X⟧} {Z : Multiset ℂ_[p]} {f : ℂ_[p]⸨X⸩}

theorem factor_eq_div (z : ℂ_[p]) :
    factor z = 1 - algebraMap ℂ_[p] ℂ_[p]⸨X⸩ z /
      ((PowerSeries.X : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) := by
  rw [factor, LaurentSeries.algebraMap_apply, PowerSeries.coe_X, div_eq_mul_inv,
    HahnSeries.inv_single, inv_one]
  change 1 - HahnSeries.single (-1 : ℤ) z =
    1 - HahnSeries.single (0 : ℤ) z * HahnSeries.single (-1 : ℤ) 1
  rw [HahnSeries.single_mul_single, zero_add, mul_one]

/-- Multiplicities are retained by the multiset. An occurrence of 0 contributes 0. -/
theorem hasLog_factorization (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hF : ∀ n : ℕ, ‖PowerSeries.coeff n (F - 1)‖ * ρ ^ n ≤ e) (he : e < 1)
    (hZ : ∀ z ∈ Z, ‖z‖ < ρ) (ha : ∀ i, ‖a i‖ ≤ B) (ha₀ : a 0 = 0) :
    HasLog ρ (PrincipalPart.differential a) ((F : ℂ_[p]⸨X⸩) * (Z.map factor).prod)
      (-(Z.map (ColemanLog.primitive (fun i => a (i + 1)))).sum) := by
  induction Z using Multiset.induction_on with
  | empty => simpa using HasLog.regular ha₀ hρ hF he
  | cons z s ih =>
    have hz := HasLog.factor_log ha hρ hρ₁ (hZ z (Multiset.mem_cons_self z s))
    have ht := ih fun w hw => hZ w (Multiset.mem_cons_of_mem hw)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      mul_left_comm, neg_add]
    exact hz.mul ht (Bound.differential hρ hρ₁ ha)

/-- The integral vanishes if all nonnegative powers are orthogonal. Testing only
the p-power subsequence and the constant would also suffice. -/
theorem sum_primitive_eq_zero (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hF : ∀ n : ℕ, ‖PowerSeries.coeff n (F - 1)‖ * ρ ^ n ≤ e) (he : e < 1)
    (hZ : ∀ z ∈ Z, ‖z‖ < ρ)
    (hf : f = (F : ℂ_[p]⸨X⸩) * (Z.map factor).prod)
    (ha : ∀ i, ‖a i‖ ≤ B) (ha₀ : a 0 = 0)
    (hortho : ∀ m : ℕ, (f ^ m * PrincipalPart.differential a).coeff 0 = 0) :
    (Z.map (ColemanLog.primitive (fun i => a (i + 1)))).sum = 0 := by
  have h := hasLog_factorization hρ hρ₁.le hF he hZ ha ha₀
  rw [← hf] at h
  exact neg_eq_zero.mp (h.eq_zero hortho)

end DiskLog

end
end DiskLog

section DiskLogDivision

/-! From disk preparation to the one-sided orthogonality theorem, without making
choices of roots or requiring separability of the prepared polynomial. -/

noncomputable section

open scoped LaurentSeries PowerSeries

namespace DiskLog

variable {p : ℕ} [Fact p.Prime] {ρ e B : ℝ} {L : ℕ} {a : ℕ → ℂ_[p]}
variable {F E : ℂ_[p]⟦X⟧} {Z : Multiset ℂ_[p]} {f : ℂ_[p]⸨X⸩}

theorem sum_primitive_of_gauss (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hF : PowerSeries.IsRestricted ρ (F - 1)) (he : DiskDivision.size ρ (F - 1) < 1)
    (hZ : ∀ z ∈ Z, ‖z‖ < ρ) (hf : f = (F : ℂ_[p]⸨X⸩) * (Z.map factor).prod)
    (ha : ∀ i, ‖a i‖ ≤ B) (ha₀ : a 0 = 0)
    (hortho : ∀ m : ℕ, (f ^ m * PrincipalPart.differential a).coeff 0 = 0) :
    (Z.map (ColemanLog.primitive (fun i => a (i + 1)))).sum = 0 :=
  sum_primitive_eq_zero hρ hρ₁ (DiskDivision.Bound.of_restricted hρ hF).le he hZ hf ha ha₀ hortho

def parameter (p : ℕ) [Fact p.Prime] : ℂ_[p]⸨X⸩ :=
  ((PowerSeries.X : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩)

theorem parameter_ne_zero (p : ℕ) [Fact p.Prime] : parameter p ≠ 0 := by
  rw [parameter, PowerSeries.coe_X]
  intro h
  have hc := congrArg (fun t : ℂ_[p]⸨X⸩ => t.coeff 1) h
  rw [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

theorem coe_linear (z : ℂ_[p]) :
    (((Polynomial.X - Polynomial.C z : Polynomial ℂ_[p]) : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) =
      parameter p * factor z := by
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, PowerSeries.coe_sub,
    PowerSeries.coe_C, parameter, PowerSeries.coe_X, factor, mul_sub, mul_one,
    HahnSeries.single_mul_single, add_neg_cancel, one_mul] <;> rfl

theorem coe_linear_product (Z : Multiset ℂ_[p]) :
    ((((Z.map (fun z => Polynomial.X - Polynomial.C z)).prod : Polynomial ℂ_[p]) :
      ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) = parameter p ^ Z.card * (Z.map factor).prod := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, PowerSeries.coe_mul,
      coe_linear, ih, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
      mul_mul_mul_comm]

theorem coe_prepared (L : ℕ) (E : ℂ_[p]⟦X⟧) :
    ((DiskDivision.prepared L E : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) =
      parameter p ^ L * ((DiskDivision.prepared L E).roots.map factor).prod := by
  have he := (IsAlgClosed.splits (DiskDivision.prepared L E)).eq_prod_roots_of_monic
    (DiskDivision.prepared_monic L E)
  have h := coe_linear_product (DiskDivision.prepared L E).roots
  rw [DiskDivision.prepared_card] at h
  exact (congrArg (fun P : Polynomial ℂ_[p] => ((P : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩)) he).trans h

theorem factorization_prepared (hE : DiskDivision.Bound ρ E e) (he : e < ρ ^ L)
    (hf : parameter p ^ L * f = ((PowerSeries.X ^ L + E : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩)) :
    f = (DiskDivision.unitFactor L E : ℂ_[p]⸨X⸩) *
      ((DiskDivision.prepared L E).roots.map factor).prod := by
  apply mul_left_cancel₀ (pow_ne_zero L (parameter_ne_zero p))
  rw [hf, DiskDivision.preparation hE he, PowerSeries.coe_mul, coe_prepared,
    mul_assoc, mul_comm _ (DiskDivision.unitFactor L E : ℂ_[p]⸨X⸩)]

theorem sum_primitive_of_preparation (hE : DiskDivision.Bound ρ E e) (he : e < ρ ^ L)
    (hρ₁ : ρ < 1)
    (hf : parameter p ^ L * f = ((PowerSeries.X ^ L + E : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩))
    (ha : ∀ i, ‖a i‖ ≤ B) (ha₀ : a 0 = 0)
    (hortho : ∀ m : ℕ, (f ^ m * PrincipalPart.differential a).coeff 0 = 0) :
    ((DiskDivision.prepared L E).roots.map
      (ColemanLog.primitive (fun i => a (i + 1)))).sum = 0 :=
  sum_primitive_eq_zero hE.pos hρ₁ (DiskDivision.unitFactor_sub_one_bound hE he).le
    (hE.ratio_lt_one he) (fun _ hz => (DiskDivision.root_bounds hE he hz).1)
    (factorization_prepared hE he hf) ha ha₀ hortho

theorem orthogonal_affine {D : ℂ_[p]⸨X⸩} (c : ℂ_[p])
    (h : ∀ m : ℕ, (f ^ m * D).coeff 0 = 0) (m : ℕ) :
    ((c • f + 1) ^ m * D).coeff 0 = 0 := by
  change test D ((c • f + 1) ^ m) = 0
  rw [add_pow, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul, map_nsmul,
    ← HahnSeries.C_mul_eq_smul, mul_pow, ← map_pow, HahnSeries.C_mul_eq_smul,
    map_smul, test_apply, h, smul_zero, smul_zero]

/-- Apply §7.1 to 1-u f directly from the section F = T^L f. -/
theorem sum_primitive_of_affine {u : ℂ_[p]} (hF : DiskDivision.Bound ρ F e)
    (hu : ‖u‖ * e < ρ ^ L) (hρ₁ : ρ < 1)
    (hf : parameter p ^ L * f = (F : ℂ_[p]⸨X⸩))
    (ha : ∀ i, ‖a i‖ ≤ B) (ha₀ : a 0 = 0)
    (hortho : ∀ m : ℕ, (f ^ m * PrincipalPart.differential a).coeff 0 = 0) :
    ((DiskDivision.prepared L ((-u) • F)).roots.map
      (ColemanLog.primitive (fun i => a (i + 1)))).sum = 0 := by
  have hE := hF.smul (-u)
  rw [norm_neg] at hE
  refine sum_primitive_of_preparation hE hu hρ₁ ?_ ha ha₀ (orthogonal_affine (-u) hortho)
  rw [mul_add, mul_one, ← HahnSeries.C_mul_eq_smul, mul_left_comm, hf,
    HahnSeries.C_mul_eq_smul, PowerSeries.coe_add, PowerSeries.coe_pow,
    PowerSeries.coe_smul, add_comm] <;> rfl

end DiskLog

end
end DiskLogDivision
