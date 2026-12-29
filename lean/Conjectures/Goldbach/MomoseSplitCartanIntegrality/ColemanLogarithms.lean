import Conjectures.Goldbach.MomoseSplitCartanIntegrality.OddPrimitives
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.IntegralNorm
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateStrassmann

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ColemanLogarithms in the Goldbach archive (Apache-2.0).

section ColemanLogPrimitive

/-!
Primitives on the open unit disk of ℂ_[p]. Index zero is the coefficient
of dT. The linear bound on the inverse denominator allows radii arbitrarily
close to one, also at p = 2.
-/

noncomputable section

open Filter Topology

namespace ColemanLog

section Primitive

variable {K ι : Type*} [NormedField K]

def term (a : ℕ → K) (z : K) (n : ℕ) : K :=
  a n * z ^ (n + 1) / ((n : K) + 1)

def primitive (a : ℕ → K) (z : K) : K := ∑' n, term a z n

@[simp] theorem primitive_zero (a : ℕ → K) : primitive a 0 = 0 := by
  simp [primitive, term]

theorem primitive_eq_formal [CharZero K] (a : ℕ → K) (z : K) :
    primitive a z = ∑' n : ℕ,
      PowerSeries.coeff (n + 1) (PrincipalPart.formalPrimitive a) * z ^ (n + 1) :=
  tsum_congr fun n => (PrincipalPart.formalPrimitive_term a z n).symm

theorem primitive_sum (s : Finset ι) (a : ι → ℕ → K) (z : K)
    (ha : ∀ i ∈ s, Summable (term (a i) z)) :
    primitive (fun n => ∑ i ∈ s, a i n) z = ∑ i ∈ s, primitive (a i) z := by
  unfold primitive
  rw [← Summable.tsum_finsetSum (f := fun i => term (a i) z) (s := s) ha]
  exact tsum_congr fun n => by simp only [term, Finset.sum_mul, Finset.sum_div]

end Primitive

variable {p : ℕ} [hp : Fact p.Prime]

theorem primitive_padic (a : ℕ → ℚ_[p]) (z : ℚ_[p]) :
    primitive a z = OddPrimitive.primitive a z := rfl

theorem primitive_embed {a : ℕ → ℚ_[p]} {z : ℚ_[p]} (h : Summable (OddPrimitive.term a z)) :
    primitive (fun n => algebraMap ℚ_[p] ℂ_[p] (a n)) (algebraMap ℚ_[p] ℂ_[p] z) =
      algebraMap ℚ_[p] ℂ_[p] (OddPrimitive.primitive a z) := by
  have hm := h.hasSum.map (algebraMap ℚ_[p] ℂ_[p])
    (AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' ℂ_[p])).continuous
  simpa only [primitive, term, OddPrimitive.primitive, OddPrimitive.term, Function.comp_apply,
    map_div₀, map_mul, map_pow, map_add, map_natCast, map_one] using hm.tsum_eq

theorem norm_inv_succ_le (n : ℕ) :
    ‖((n : ℂ_[p]) + 1)⁻¹‖ ≤ ((n + 1 : ℕ) : ℝ) := by
  have h := norm_algebraMap' ℂ_[p] (((n : ℚ_[p]) + 1)⁻¹)
  rw [map_inv₀, map_add, map_natCast, map_one] at h
  have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [h, ← Nat.cast_add_one, norm_inv, Padic.norm_eq_zpow_neg_valuation hn,
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.succ_pos n) (pow_multiplicity_dvd p (n + 1))

variable {z : ℂ_[p]} {a : ℕ → ℂ_[p]} {B : ℝ}

theorem norm_term_le (ha : ∀ i, ‖a i‖ ≤ B) (z : ℂ_[p]) (n : ℕ) :
    ‖term a z n‖ ≤ B * (((n + 1 : ℕ) : ℝ) * ‖z‖ ^ (n + 1)) := by
  have hB := (norm_nonneg _).trans (ha n)
  rw [term, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ B * ‖z‖ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (ha n) (by positivity))
        (norm_inv_succ_le (p := p) n) (norm_nonneg _) (by positivity)
    _ = _ := by ac_rfl

private theorem summable_bound (B : ℝ) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => B * (((n + 1 : ℕ) : ℝ) * ‖z‖ ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) * ‖z‖ ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖‖z‖‖ < 1 by simpa using hz)
  exact ((summable_nat_add_iff 1).mpr h).mul_left B

theorem summable_term (ha : ∀ i, ‖a i‖ ≤ B) (hz : ‖z‖ < 1) :
    Summable (term a z) :=
  Summable.of_norm_bounded (summable_bound B hz) (norm_term_le ha z)

/-- Coefficientwise convergence of a uniformly bounded family suffices
to pass to the primitive at any fixed point of the open disk. -/
theorem tendsto_primitive {A : ℕ → ℕ → ℂ_[p]} (hA : ∀ r n, ‖A r n‖ ≤ B)
    (h : ∀ n, Tendsto (fun r => A r n) atTop (𝓝 (a n))) (hz : ‖z‖ < 1) :
    Tendsto (fun r => primitive (A r) z) atTop (𝓝 (primitive a z)) := by
  unfold primitive
  refine tendsto_tsum_of_dominated_convergence (summable_bound B hz) ?_
    (Eventually.of_forall fun r => norm_term_le (hA r) z)
  exact fun n => ((h n).mul_const (z ^ (n + 1))).div_const ((n : ℂ_[p]) + 1)

end ColemanLog

end
end ColemanLogPrimitive

section ColemanLogPowers

/-!
Multiplicative identities for the limit of (x^(p^r) - 1) / p^r.
The existence of this limit is proved separately for power series values.
-/

noncomputable section

open Filter Topology

namespace ColemanLog

variable {p : ℕ} [hp : Fact p.Prime]

def scaledPower (x : ℂ_[p]) (r : ℕ) : ℂ_[p] :=
  (x ^ (p ^ r) - 1) / (p : ℂ_[p]) ^ r

def HasLog (x u : ℂ_[p]) : Prop := Tendsto (scaledPower x) atTop (𝓝 u)

namespace HasLog

variable {x y u v : ℂ_[p]}

theorem unique (hx : HasLog x u) (hy : HasLog x v) : u = v :=
  tendsto_nhds_unique hx hy

theorem one : HasLog (1 : ℂ_[p]) 0 := by
  unfold HasLog scaledPower
  simp only [one_pow, sub_self, zero_div]
  exact tendsto_const_nhds

theorem tendsto_pow (hx : HasLog x u) :
    Tendsto (fun r : ℕ => x ^ (p ^ r)) atTop (𝓝 1) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (YapNorm.norm_prime_lt_one p)
  have h := (Tendsto.mul hx h0).add_const (1 : ℂ_[p])
  rw [mul_zero, zero_add] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  have hn : (p : ℂ_[p]) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [scaledPower, div_mul_cancel₀ _ hn, sub_add_cancel]

theorem ne_zero (hx : HasLog x u) : x ≠ 0 := by
  rintro rfl
  have h : Tendsto (fun r : ℕ => (0 : ℂ_[p]) ^ (p ^ r)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    exact (zero_pow (pow_ne_zero r hp.out.ne_zero)).symm
  exact zero_ne_one (tendsto_nhds_unique h hx.tendsto_pow)

theorem mul (hx : HasLog x u) (hy : HasLog y v) : HasLog (x * y) (u + v) := by
  have h := (Tendsto.mul hx hy.tendsto_pow).add hy
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [scaledPower, mul_pow, div_eq_mul_inv]
  ring

theorem inv (hx : HasLog x u) : HasLog x⁻¹ (-u) := by
  have h := (Tendsto.neg hx).mul (hx.tendsto_pow.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  rw [scaledPower, scaledPower, inv_pow, ← neg_div, neg_sub, div_mul_eq_mul_div,
    sub_mul, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hx.ne_zero)]

theorem pow (hx : HasLog x u) (n : ℕ) : HasLog (x ^ n) (n • u) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hx

theorem zpow (hx : HasLog x u) (m : ℤ) : HasLog (x ^ m) (m • u) := by
  cases m with
  | ofNat n =>
    change HasLog (x ^ (n : ℤ)) ((n : ℤ) • u)
    rw [zpow_natCast, natCast_zsmul]
    exact hx.pow n
  | negSucc n =>
    change HasLog (x ^ (-((n + 1 : ℕ) : ℤ))) ((-((n + 1 : ℕ) : ℤ)) • u)
    rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]
    exact (hx.pow (n + 1)).inv

theorem prod {ι : Type*} (s : Finset ι) (f g : ι → ℂ_[p])
    (h : ∀ i ∈ s, HasLog (f i) (g i)) :
    HasLog (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eq_zero (hx : HasLog x u) (h : x = 1) : u = 0 := by
  rw [h] at hx
  exact hx.unique one

end HasLog
end ColemanLog

end
end ColemanLogPowers

section ColemanLog

/-!
Equation (9) of InertAll §6.1. Each normalized integral unit G satisfies

  (G(z)^(p^r) - 1) / p^r  →  primitive (G'/G) z.

This identifies the primitive by a multiplicative limit on the entire
open disk. The norm fixed-point condition is only used upstream.
-/

noncomputable section

open Filter Topology PowerSeries YapNorm

namespace ColemanLog

variable {p : ℕ} [hp : Fact p.Prime] {G : PowerSeries ℤ_[p]} {z : ℂ_[p]}

def coeffs (D : PowerSeries ℤ_[p]) (n : ℕ) : ℂ_[p] := embed (coeff n D)

theorem norm_coeffs_le_one (D : PowerSeries ℤ_[p]) (n : ℕ) : ‖coeffs D n‖ ≤ 1 := by
  rw [coeffs, norm_embed]
  exact PadicInt.norm_le_one _

def logPrimitive (G : PowerSeries ℤ_[p]) (z : ℂ_[p]) : ℂ_[p] :=
  primitive (coeffs (logDerivative G)) z

@[simp] theorem logPrimitive_zero (G : PowerSeries ℤ_[p]) : logPrimitive G 0 = 0 :=
  primitive_zero _

theorem summable_logPrimitive (G : PowerSeries ℤ_[p]) (hz : ‖z‖ < 1) :
    Summable (term (coeffs (logDerivative G)) z) :=
  summable_term (norm_coeffs_le_one _) hz

theorem derivative_pow_eq (hG : constantCoeff G = 1) (N : ℕ) :
    derivative (G ^ N) = (N : PowerSeries ℤ_[p]) * (logDerivative G * G ^ N) := by
  induction N with
  | zero => simp [derivative_one]
  | succ N ih =>
    rw [pow_succ, derivative.leibniz, ih, ← logDerivative_mul hG, smul_eq_mul,
      smul_eq_mul, Nat.cast_add_one]
    ring

theorem coeff_pow_succ (hG : constantCoeff G = 1) (N n : ℕ) :
    coeffs (G ^ N) (n + 1) =
      (N : ℂ_[p]) * coeffs (logDerivative G * G ^ N) n / ((n : ℂ_[p]) + 1) := by
  have he := congrArg (coeff (R := ℤ_[p]) n) (derivative_pow_eq hG N)
  rw [coeff_derivative, coeff_natCast_mul] at he
  have hn : (n : ℂ_[p]) + 1 ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  apply (eq_div_iff hn).mpr
  simpa only [coeffs, map_mul, map_add, map_natCast, map_one] using congrArg embed he

/-- All positive coefficients tend to zero. At a fixed index n + 1 the
loss from division by n + 1 is constant throughout the sequence. -/
theorem tendsto_coeffs_pow (hG : constantCoeff G = 1) (i : ℕ) :
    Tendsto (fun r : ℕ => coeffs (G ^ (p ^ r)) i) atTop (𝓝 (coeffs 1 i : ℂ_[p])) := by
  cases i with
  | zero =>
    simp only [coeffs, coeff_zero_eq_constantCoeff_apply, map_pow, hG, one_pow, map_one]
    exact tendsto_const_nhds
  | succ n =>
    have h : Tendsto (fun r : ℕ => (p : ℂ_[p]) ^ r *
        coeffs (logDerivative G * G ^ (p ^ r)) n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun r => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one p))
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_coeffs_le_one _ _)
    have hz : coeffs (1 : PowerSeries ℤ_[p]) (n + 1) = 0 := by
      simp [coeffs, coeff_one]
    simpa only [coeff_pow_succ hG, Nat.cast_pow, hz, zero_div] using
      h.div_const ((n : ℂ_[p]) + 1)

theorem tendsto_coeffs_mul_pow (hG : constantCoeff G = 1) (D : PowerSeries ℤ_[p]) (i : ℕ) :
    Tendsto (fun r : ℕ => coeffs (D * G ^ (p ^ r)) i) atTop (𝓝 (coeffs D i)) := by
  have h : Tendsto (fun r : ℕ => coeffs (D * G ^ (p ^ r)) i) atTop
      (𝓝 (coeffs (D * 1) i)) := by
    simp only [coeffs, coeff_mul, map_sum, map_mul]
    exact tendsto_finsetSum _ fun ij _ => tendsto_const_nhds.mul (tendsto_coeffs_pow hG ij.2)
  rwa [mul_one] at h

/-- Exact primitive identity before passage to the limit. -/
theorem value_pow_sub_one (hG : constantCoeff G = 1) (hz : ‖z‖ < 1) (N : ℕ) :
    value G z ^ N - 1 =
      (N : ℂ_[p]) * primitive (coeffs (logDerivative G * G ^ N)) z := by
  have he : value G z ^ N = value (G ^ N) z := (map_pow (evalHom hz) G N).symm
  rw [he, value, (hasSum_value hz (G ^ N)).summable.tsum_eq_zero_add, pow_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply, map_pow, hG, one_pow,
    map_one, add_sub_cancel_left, primitive, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  change coeffs (G ^ N) (n + 1) * z ^ (n + 1) = _
  rw [coeff_pow_succ hG, term, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem hasLog_value (hG : constantCoeff G = 1) (hz : ‖z‖ < 1) :
    HasLog (value G z) (logPrimitive G z) := by
  have h := tendsto_primitive (A := fun r : ℕ => coeffs (logDerivative G * G ^ (p ^ r)))
    (fun r => norm_coeffs_le_one _) (tendsto_coeffs_mul_pow hG (logDerivative G)) hz
  refine h.congr' (Eventually.of_forall fun r => ?_)
  have hn : (p : ℂ_[p]) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [scaledPower, value_pow_sub_one hG hz, Nat.cast_pow, mul_div_cancel_left₀ _ hn]

variable {ι : Type*}

/-- Equation (9), allowing coincident points and the cusp. -/
theorem sum_eq_zero_of_prod_eq_one (hG : constantCoeff G = 1) (s : Finset ι)
    (t : ι → ℂ_[p]) (ht : ∀ i ∈ s, ‖t i‖ < 1) (hprod : (∏ i ∈ s, value G (t i)) = 1) :
    (∑ i ∈ s, logPrimitive G (t i)) = 0 :=
  (HasLog.prod s (fun i => value G (t i)) (fun i => logPrimitive G (t i))
    (fun i hi => hasLog_value hG (ht i hi))).eq_zero hprod

/-- The same result for an arbitrary signed divisor. -/
theorem sum_eq_zero_of_prod_zpow_eq_one (hG : constantCoeff G = 1) (s : Finset ι)
    (t : ι → ℂ_[p]) (m : ι → ℤ) (ht : ∀ i ∈ s, ‖t i‖ < 1)
    (hprod : (∏ i ∈ s, value G (t i) ^ m i) = 1) :
    (∑ i ∈ s, m i • logPrimitive G (t i)) = 0 :=
  (HasLog.prod s (fun i => value G (t i) ^ m i) (fun i => m i • logPrimitive G (t i))
    (fun i hi => (hasLog_value hG (ht i hi)).zpow (m i))).eq_zero hprod

end ColemanLog

end
end ColemanLog

section ColemanLogRoots

/-!
The two local operations in InertAll §5.2 (7). Summing over w^d = z
keeps the coefficients with one-based index divisible by d. Substituting
z^a inserts zeros and multiplies the retained coefficients by a.
-/

noncomputable section

namespace ColemanLog

section Roots

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem sum_pow_roots {d : ℕ} (hd : 0 < d) {t : K} (ht : t ≠ 0) (n : ℕ) :
    (∑ w ∈ Polynomial.nthRootsFinset d t, w ^ n) =
      if d ∣ n then (d : K) * t ^ (n / d) else 0 := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K d
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t hd
  have he : (∑ w ∈ Polynomial.nthRootsFinset d t, w ^ n) =
      ∑ j ∈ Finset.range d, (ζ ^ j * u) ^ n := by
    rw [Finset.sum_eq_multiset_sum, Polynomial.nthRootsFinset_def,
      Multiset.toFinset_val, (hζ.nthRoots_nodup ht).dedup]
    simp only [hζ.nthRoots_eq hu, Multiset.map_map, Function.comp_def,
      Finset.sum_eq_multiset_sum, Finset.range_val]
  rw [he]
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    have hroot (j : ℕ) : (ζ ^ j * u) ^ d = t := by
      rw [mul_pow, pow_right_comm ζ j d, hζ.pow_eq_one, one_pow, one_mul, hu]
    simp only [pow_mul, hroot, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.mul_div_cancel_left _ hd]
  · have hn' : ζ ^ n ≠ 1 := mt (hζ.pow_eq_one_iff_dvd n).mp hn
    calc
      _ = (∑ j ∈ Finset.range d, (ζ ^ n) ^ j) * u ^ n := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, pow_right_comm ζ j n]
      _ = 0 := by
        rw [geom_sum_eq hn', pow_right_comm ζ n d, hζ.pow_eq_one, one_pow,
          sub_self, zero_div, zero_mul]

end Roots

section Coefficients

variable {K : Type*} [NormedField K]

def traceCoeff (d : ℕ) (c : ℕ → K) (n : ℕ) : K := c (d * (n + 1) - 1)

def pullCoeff (a : ℕ) (c : ℕ → K) (n : ℕ) : K :=
  if a ∣ n + 1 then a • c ((n + 1) / a - 1) else 0

/-- With a dummy zero term the exponent is exactly the summation index. -/
private def nthTerm (c : ℕ → K) (z : K) (n : ℕ) : K :=
  c (n - 1) * z ^ n / (n : K)

private theorem nthTerm_succ (c : ℕ → K) (z : K) (n : ℕ) :
    nthTerm c z (n + 1) = term c z n := by
  simp only [nthTerm, term, Nat.add_sub_cancel, Nat.cast_add_one]

private theorem summable_nthTerm {c : ℕ → K} {z : K} (h : Summable (term c z)) :
    Summable (nthTerm c z) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [nthTerm_succ] using h

private theorem primitive_eq_tsum {c : ℕ → K} {z : K} (h : Summable (nthTerm c z)) :
    primitive c z = ∑' n, nthTerm c z n := by
  rw [h.tsum_eq_zero_add]
  have hz : nthTerm c z 0 = 0 := by simp [nthTerm]
  simp only [hz, zero_add, nthTerm_succ, primitive]

private theorem tsum_multiples {d : ℕ} (hd : 0 < d) (f : ℕ → K)
    (h : ∀ n, ¬ d ∣ n → f n = 0) :
    (∑' n, f n) = ∑' k, f (d * k) := by
  have hinj : Function.Injective (fun k : ℕ => d * k) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  symm
  apply hinj.tsum_eq
  intro n hn
  have hdvd : d ∣ n := by
    by_contra hno
    exact hn (h n hno)
  obtain ⟨k, rfl⟩ := hdvd
  exact ⟨k, rfl⟩

end Coefficients

variable {p : ℕ} [Fact p.Prime] {z : ℂ_[p]} {c : ℕ → ℂ_[p]} {B : ℝ} {a d : ℕ}

theorem traceCoeff_bound (hc : ∀ i, ‖c i‖ ≤ B) (d n : ℕ) : ‖traceCoeff d c n‖ ≤ B :=
  hc _

theorem pullCoeff_bound (hc : ∀ i, ‖c i‖ ≤ B) (a n : ℕ) : ‖pullCoeff a c n‖ ≤ B := by
  unfold pullCoeff
  split_ifs
  · rw [nsmul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ a)).trans
      (hc _)
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hc 0)

theorem sum_primitive_roots (hd : 0 < d) (hc : ∀ i, ‖c i‖ ≤ B) (hz : ‖z‖ < 1) :
    (∑ w ∈ Polynomial.nthRootsFinset d z, primitive c w) = primitive (traceCoeff d c) z := by
  by_cases hz0 : z = 0
  · subst z
    rw [primitive_zero]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw0 : w = 0 := eq_zero_of_pow_eq_zero ((Polynomial.mem_nthRootsFinset hd _).mp hw)
    rw [hw0, primitive_zero]
  have hs (w : ℂ_[p]) (hw : w ∈ Polynomial.nthRootsFinset d z) :
      Summable (nthTerm c w) :=
    summable_nthTerm (summable_term hc (YapNorm.root_lt_one hz hd hw))
  have he (n : ℕ) : (∑ w ∈ Polynomial.nthRootsFinset d z, nthTerm c w n) =
      c (n - 1) * (if d ∣ n then (d : ℂ_[p]) * z ^ (n / d) else 0) / (n : ℂ_[p]) := by
    unfold nthTerm
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_pow_roots hd hz0]
  calc
    _ = ∑' n, ∑ w ∈ Polynomial.nthRootsFinset d z, nthTerm c w n := by
      rw [Summable.tsum_finsetSum (f := nthTerm c) (s := Polynomial.nthRootsFinset d z) hs]
      exact Finset.sum_congr rfl fun w hw => primitive_eq_tsum (hs w hw)
    _ = ∑' k, ∑ w ∈ Polynomial.nthRootsFinset d z, nthTerm c w (d * k) := by
      apply tsum_multiples hd
      intro n hn
      rw [he, if_neg hn, mul_zero, zero_div]
    _ = _ := by
      rw [primitive_eq_tsum (summable_nthTerm (summable_term (traceCoeff_bound hc d) hz))]
      refine tsum_congr fun k => ?_
      cases k with
      | zero => simp [nthTerm]
      | succ k =>
        rw [he, if_pos (dvd_mul_right d _), Nat.mul_div_cancel_left _ hd,
          nthTerm_succ, term, traceCoeff, Nat.cast_mul, Nat.cast_add_one,
          mul_left_comm _ (d : ℂ_[p]), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')]

theorem primitive_power (ha : 0 < a) (hc : ∀ i, ‖c i‖ ≤ B) (hz : ‖z‖ < 1) :
    primitive c (z ^ a) = primitive (pullCoeff a c) z := by
  have hza : ‖z ^ a‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz ha.ne'
  rw [primitive_eq_tsum (summable_nthTerm (summable_term hc hza)),
    primitive_eq_tsum (summable_nthTerm (summable_term (pullCoeff_bound hc a) hz))]
  have hs (n : ℕ) (hn : ¬ a ∣ n) : nthTerm (pullCoeff a c) z n = 0 := by
    cases n with
    | zero => simp [nthTerm]
    | succ n => rw [nthTerm_succ, term, pullCoeff, if_neg hn, zero_mul, zero_div]
  rw [tsum_multiples ha _ hs]
  refine tsum_congr fun k => ?_
  cases k with
  | zero => simp [nthTerm]
  | succ k =>
    have hpos : 1 ≤ a * (k + 1) := Nat.mul_pos ha (Nat.succ_pos k)
    rw [nthTerm_succ, term, nthTerm, pullCoeff, Nat.sub_add_cancel hpos,
      if_pos (dvd_mul_right a _), Nat.mul_div_cancel_left _ ha, Nat.add_sub_cancel,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_add_one, pow_mul, mul_assoc,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ha.ne')]

theorem sum_primitive_roots_power (ha : 0 < a) (hd : 0 < d)
    (hc : ∀ i, ‖c i‖ ≤ B) (hz : ‖z‖ < 1) :
    (∑ w ∈ Polynomial.nthRootsFinset d (z ^ a), primitive c w) =
      primitive (pullCoeff a (traceCoeff d c)) z := by
  have hza : ‖z ^ a‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz ha.ne'
  rw [sum_primitive_roots hd hc hza, primitive_power ha (traceCoeff_bound hc d) hz]

end ColemanLog

end
end ColemanLogRoots

section ColemanLogHecke

/-!
Assembly of the local Hecke formula (7). The place p of integration
is independent of the prime level q. Row n is the operator T_(n+1).
-/

noncomputable section

namespace ColemanLog

section Coefficients

variable {K : Type*} [NormedField K]

def hecke (q : ℕ) (c : ℕ → K) (n i : ℕ) : K :=
  ∑ a ∈ (Nat.gcd (n + 1) (i + 1)).divisors.filter (fun a => ¬ q ∣ a),
    a • c ((n + 1) * (i + 1) / a ^ 2 - 1)

private theorem div_square {a N I : ℕ} (ha : 0 < a) (hN : a ∣ N) (hI : a ∣ I) :
    N * I / a ^ 2 = (N / a) * (I / a) := by
  apply Nat.div_eq_of_eq_mul_left (pow_pos ha 2)
  rw [sq, mul_mul_mul_comm, Nat.div_mul_cancel hN, Nat.div_mul_cancel hI]

/-- The branch with w^(N/a) = z^a contributes to index i+1 exactly
when a divides i+1. -/
theorem hecke_eq_sum (q : ℕ) (c : ℕ → K) (n : ℕ) :
    hecke q c n = fun i =>
      ∑ a ∈ (n + 1).divisors.filter (fun a => ¬ q ∣ a),
        pullCoeff a (traceCoeff ((n + 1) / a) c) i := by
  funext i
  have hg : Nat.gcd (n + 1) (i + 1) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos n)).ne'
  have hs : (Nat.gcd (n + 1) (i + 1)).divisors.filter (fun a => ¬ q ∣ a) =
      ((n + 1).divisors.filter (fun a => ¬ q ∣ a)).filter (fun a => a ∣ i + 1) := by
    ext a
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hg, Nat.succ_ne_zero,
      and_true]
    tauto
  unfold hecke pullCoeff
  rw [hs, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨haN, haI⟩ := Finset.mem_filter.mp ha
  have hN := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp haN).1
  have hpos := Nat.pos_of_dvd_of_pos haI (Nat.succ_pos i)
  have hdiv := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) haI) hpos
  rw [traceCoeff, Nat.sub_add_cancel hdiv, div_square hpos hN haI]

end Coefficients

variable {p : ℕ} [Fact p.Prime]

theorem hecke_padic (q : ℕ) (c : ℕ → ℚ_[p]) (n : ℕ) :
    hecke q c n = OddPrimitive.hecke q c n := rfl

theorem hecke_embed (q : ℕ) (c : ℕ → ℚ_[p]) (n : ℕ) :
    hecke q (fun i => algebraMap ℚ_[p] ℂ_[p] (c i)) n =
      fun i => algebraMap ℚ_[p] ℂ_[p] (OddPrimitive.hecke q c n i) := by
  funext i
  simp only [hecke, OddPrimitive.hecke, map_sum, map_nsmul]

variable {c : ℕ → ℂ_[p]} {B : ℝ} {z : ℂ_[p]}

theorem hecke_bound (q n : ℕ) (hc : ∀ i, ‖c i‖ ≤ B) (i : ℕ) :
    ‖hecke q c n i‖ ≤ B := by
  rw [hecke_eq_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hc 0))
    fun a _ => pullCoeff_bound (traceCoeff_bound hc ((n + 1) / a)) a i

/-- The local trace on a single point, including z = 0. Each divisor a
of n+1 prime to q supplies a separate finite set of roots. -/
theorem sum_primitive_hecke (q n : ℕ) (hc : ∀ i, ‖c i‖ ≤ B) (hz : ‖z‖ < 1) :
    (∑ a ∈ (n + 1).divisors.filter (fun a => ¬ q ∣ a),
      ∑ w ∈ Polynomial.nthRootsFinset ((n + 1) / a) (z ^ a), primitive c w) =
      primitive (hecke q c n) z := by
  let s := (n + 1).divisors.filter (fun a => ¬ q ∣ a)
  let f := fun a => pullCoeff a (traceCoeff ((n + 1) / a) c)
  have hs : ∀ a ∈ s, Summable (term (f a) z) := fun a _ =>
    summable_term (pullCoeff_bound (traceCoeff_bound hc ((n + 1) / a)) a) hz
  rw [hecke_eq_sum]
  refine Eq.trans ?_ (primitive_sum s f z hs).symm
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
  have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  exact sum_primitive_roots_power hpos (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hpos)
    hc hz

/-- Equation (7) on a finite divisor with signed multiplicities. -/
theorem sum_primitive_hecke_divisor {ι : Type*} (q n : ℕ) (hc : ∀ i, ‖c i‖ ≤ B)
    (s : Finset ι) (t : ι → ℂ_[p]) (m : ι → ℤ) (ht : ∀ j ∈ s, ‖t j‖ < 1) :
    (∑ j ∈ s, m j • (∑ a ∈ (n + 1).divisors.filter (fun a => ¬ q ∣ a),
      ∑ w ∈ Polynomial.nthRootsFinset ((n + 1) / a) (t j ^ a), primitive c w)) =
      ∑ j ∈ s, m j • primitive (hecke q c n) (t j) := by
  exact Finset.sum_congr rfl fun j hj => by rw [sum_primitive_hecke q n hc (ht j hj)]

end ColemanLog

end
end ColemanLogHecke

section ColemanLogDivisor

/-!
The additive divisor pairing in (7) and (9), in the format of
HeckeDual.assemble. The disk contains the cusp with its ramification
multiplicity. Different branches add as divisors even if they meet.
-/

open scoped Classical
noncomputable section

namespace ColemanLog

abbrev Disk (p : ℕ) [Fact p.Prime] := {z : ℂ_[p] // ‖z‖ < 1}
abbrev Divisor (p : ℕ) [Fact p.Prime] := Disk p →₀ ℤ

variable {p : ℕ} [Fact p.Prime]

def powerPoint (x : Disk p) {a : ℕ} (ha : 0 < a) : Disk p :=
  ⟨x.val ^ a, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) x.property ha.ne'⟩

def rootDivisor (x : Disk p) {d : ℕ} (hd : 0 < d) : Divisor p :=
  if x.val = 0 then Finsupp.single x (d : ℤ) else
    ∑ w : Polynomial.nthRootsFinset d x.val,
      Finsupp.single (⟨w.val, YapNorm.root_lt_one x.property hd w.property⟩ : Disk p) 1

private def indices (q n : ℕ) : Finset ℕ :=
  (n + 1).divisors.filter (fun a => ¬ q ∣ a)

private theorem branch_pos {q n : ℕ} (a : indices q n) :
    0 < a.val ∧ 0 < (n + 1) / a.val := by
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp a.property).1
  have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  exact ⟨hpos, Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hpos⟩

def pointImage (q n : ℕ) (x : Disk p) : Divisor p :=
  ∑ a : indices q n, rootDivisor (powerPoint x (branch_pos a).1) (branch_pos a).2

def heckeDivisor (q n : ℕ) : Divisor p →ₗ[ℤ] Divisor p :=
  Finsupp.linearCombination ℤ (pointImage q n)

variable {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
variable (A : W →ₗ[ℂ_[p]] (ℕ → ℂ_[p])) (hA : ∀ v, ∃ B : ℝ, ∀ i, ‖A v i‖ ≤ B)

/-- The coefficient bound may depend on the differential. -/
def pointIntegral (x : Disk p) : Module.Dual ℂ_[p] W where
  toFun v := primitive (A v) x.val
  map_add' v w := by
    obtain ⟨_, hv⟩ := hA v
    obtain ⟨_, hw⟩ := hA w
    simp only [map_add, primitive]
    rw [← (summable_term hv x.property).tsum_add (summable_term hw x.property)]
    exact tsum_congr fun n => by simp only [term, Pi.add_apply, add_mul, add_div]
  map_smul' a v := by
    change primitive (A (a • v)) x.val = a * primitive (A v) x.val
    rw [map_smul, primitive, primitive, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [term, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]

def integral : Divisor p →+ Module.Dual ℂ_[p] W :=
  (Finsupp.linearCombination ℤ (pointIntegral A hA)).toAddMonoidHom

theorem integral_single (x : Disk p) (m : ℤ) (v : W) :
    integral A hA (Finsupp.single x m) v = m • primitive (A v) x.val := by
  change Finsupp.linearCombination ℤ (pointIntegral A hA) (Finsupp.single x m) v =
    m • pointIntegral A hA x v
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply]

theorem integral_rootDivisor (x : Disk p) {d : ℕ} (hd : 0 < d) (v : W) :
    integral A hA (rootDivisor x hd) v =
      ∑ w ∈ Polynomial.nthRootsFinset d x.val, primitive (A v) w := by
  unfold rootDivisor
  split_ifs with hx
  · rw [integral_single, hx, primitive_zero, smul_zero]
    symm
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw0 : w = 0 := eq_zero_of_pow_eq_zero ((Polynomial.mem_nthRootsFinset hd _).mp hw)
    rw [hw0, primitive_zero]
  · rw [map_sum, LinearMap.sum_apply]
    refine Eq.trans ?_ (Finset.sum_coe_sort (Polynomial.nthRootsFinset d x.val) (primitive (A v)))
    exact Finset.sum_congr rfl fun w _ => by rw [integral_single, one_smul]

theorem integral_pointImage (q n : ℕ) (x : Disk p) (v : W) :
    integral A hA (pointImage q n x) v = primitive (hecke q (A v) n) x.val := by
  obtain ⟨_, hv⟩ := hA v
  have he := Finset.sum_coe_sort (indices q n) (fun a =>
    ∑ w ∈ Polynomial.nthRootsFinset ((n + 1) / a) (x.val ^ a), primitive (A v) w)
  rw [pointImage, map_sum, LinearMap.sum_apply]
  refine Eq.trans ?_ (he.trans (sum_primitive_hecke q n hv x.property))
  exact Finset.sum_congr rfl fun a _ =>
    integral_rootDivisor A hA (powerPoint x (branch_pos a).1) (branch_pos a).2 v

/-- The hpair input of HeckeDual.assemble, for every divisor on the disk. -/
theorem integral_hecke (q n : ℕ) (T : Module.End ℂ_[p] W)
    (hT : ∀ v, A (T v) = hecke q (A v) n) (D : Divisor p) (v : W) :
    integral A hA (heckeDivisor q n D) v = integral A hA D (T v) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, LinearMap.add_apply, hD, hE]
  | single x m =>
    rw [heckeDivisor, Finsupp.linearCombination_single, map_zsmul, LinearMap.smul_apply,
      integral_single, integral_pointImage, hT]

/-- Pass directly from a list of indexed points to the divisor integral.
Repeated parameters contribute with their total multiplicity. -/
theorem integral_sum_zero_of_prod {ι : Type*} {G : PowerSeries ℤ_[p]}
    (hG : PowerSeries.constantCoeff G = 1) (ω : W) (hω : A ω = coeffs (YapNorm.logDerivative G))
    (s : Finset ι) (t : ι → Disk p) (m : ι → ℤ)
    (hprod : (∏ i ∈ s, YapNorm.value G (t i).val ^ m i) = 1) :
    integral A hA (∑ i ∈ s, Finsupp.single (t i) (m i)) ω = 0 := by
  rw [map_sum, LinearMap.sum_apply]
  have he := sum_eq_zero_of_prod_zpow_eq_one hG s (fun i => (t i).val) m
    (fun i _ => (t i).property) hprod
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [integral_single, hω, logPrimitive]

/-- The hvan input of HeckeDual.assemble for a signed product identity. -/
theorem integral_zero_of_prod {G : PowerSeries ℤ_[p]} (hG : PowerSeries.constantCoeff G = 1)
    (ω : W) (hω : A ω = coeffs (YapNorm.logDerivative G)) (D : Divisor p)
    (hprod : (∏ x ∈ D.support, YapNorm.value G x.val ^ D x) = 1) :
    integral A hA D ω = 0 := by
  have he := integral_sum_zero_of_prod A hA hG ω hω D.support (fun x => x) (fun x => D x) hprod
  have hD : (∑ x ∈ D.support, Finsupp.single x (D x)) = D := Finsupp.sum_single D
  rwa [hD] at he

end ColemanLog

end
end ColemanLogDivisor

section ColemanLogResultant

/-! Functoriality of the resultant with prescribed polynomial images.
Both coefficient rings remain abstract throughout this file. -/

namespace ColemanLog

variable {R S : Type*} [CommRing R] [CommRing S]
variable (φ : R →+* S) (d : ℕ)

set_option maxHeartbeats 500000 in
theorem map_resultant_of_eq (P Q : Polynomial R) (U V : Polynomial S)
    (hP : P.map φ = U) (hQ : Q.map φ = V) :
    φ (Polynomial.resultant P Q d d) = Polynomial.resultant U V d d :=
  (Polynomial.resultant_map_map P Q d d φ).symm.trans
    ((congrArg (fun A => Polynomial.resultant A (Q.map φ) d d) hP).trans
      (congrArg (fun B => Polynomial.resultant U B d d) hQ))

set_option maxHeartbeats 500000 in
theorem map_cover_poly (x : R) (y : S) (hx : φ x = y) :
    (Polynomial.X ^ d - Polynomial.C x).map φ = Polynomial.X ^ d - Polynomial.C y := by
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hx]

set_option maxHeartbeats 500000 in
theorem map_remainder_sum (b : Fin d → R) (c : Fin d → S) (hb : ∀ i, φ (b i) = c i) :
    (∑ i : Fin d, Polynomial.C (b i) * Polynomial.X ^ i.val).map φ =
      ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.val := by
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hb i]

end ColemanLog

end ColemanLogResultant

section ColemanLogMapNorm

/-! Specialization of the polynomial identities to the coefficient map
on formal series. Only the block identity uses individual coefficients. -/

open PowerSeries YapNorm

namespace ColemanLog

variable {R S : Type*} [CommRing R] [CommRing S]
variable (f : R →+* S) (d : ℕ) (F : PowerSeries R)

set_option maxHeartbeats 500000 in
private theorem map_block (i : Fin d) :
    PowerSeries.map f (block d F i) = block d (PowerSeries.map f F) i := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_map, block, coeff_mk]

set_option maxHeartbeats 500000 in
private theorem map_remainderPoly :
    (remainderPoly d F).map (PowerSeries.map f) = remainderPoly d (PowerSeries.map f F) :=
  map_remainder_sum (R := PowerSeries R) (S := PowerSeries S) (PowerSeries.map f) d
    (block d F) (block d (PowerSeries.map f F)) (map_block f d F)

set_option maxHeartbeats 500000 in
private theorem map_cover :
    (Polynomial.X ^ d - Polynomial.C (X : PowerSeries R)).map (PowerSeries.map f) =
      Polynomial.X ^ d - Polynomial.C (X : PowerSeries S) :=
  map_cover_poly (R := PowerSeries R) (S := PowerSeries S) (PowerSeries.map f) d X X
    (PowerSeries.map_X f)

set_option maxHeartbeats 500000 in
theorem map_norm :
    PowerSeries.map f (formalNorm d F) = formalNorm d (PowerSeries.map f F) :=
  map_resultant_of_eq (R := PowerSeries R) (S := PowerSeries S) (PowerSeries.map f) d
    (Polynomial.X ^ d - Polynomial.C X) (remainderPoly d F)
    (Polynomial.X ^ d - Polynomial.C X) (remainderPoly d (PowerSeries.map f F))
    (map_cover f d) (map_remainderPoly f d F)

end ColemanLog

end ColemanLogMapNorm

section ColemanLogTransform

/-!
An integral representative for the multiplicative Hecke transform.
Along a branch w^d = z^a first take the norm of degree d and then
replace T by T^a. The latter substitution commutes with the p-norm
when a is prime to p.
-/

noncomputable section

open PowerSeries YapNorm

namespace ColemanLog

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def branch (a d : ℕ) (F : PowerSeries R) : PowerSeries R :=
  if ha : a = 0 then 1 else expand a ha (formalNorm d F)

def heckeSeries (q n : ℕ) (F : PowerSeries R) : PowerSeries R :=
  ∏ a ∈ (n + 1).divisors.filter (fun a => ¬ q ∣ a), branch a ((n + 1) / a) F

theorem map_branch (f : R →+* S) (a d : ℕ) (F : PowerSeries R) :
    PowerSeries.map f (branch a d F) = branch a d (PowerSeries.map f F) := by
  unfold branch
  split_ifs
  · exact map_one _
  · rw [map_expand, map_norm]

theorem map_heckeSeries (f : R →+* S) (q n : ℕ) (F : PowerSeries R) :
    PowerSeries.map f (heckeSeries q n F) = heckeSeries q n (PowerSeries.map f F) := by
  simp only [heckeSeries, map_prod, map_branch]

theorem constant_heckeSeries {F : PowerSeries R} (q n : ℕ) (hF : constantCoeff F = 1) :
    constantCoeff (heckeSeries q n F) = 1 := by
  rw [heckeSeries, map_prod]
  refine Finset.prod_eq_one fun a ha => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
  have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hpos
  rw [branch, dite_eq_right hpos.ne', constantCoeff_expand, constantCoeff_formalNorm hd.ne',
    hF, one_pow]

end Algebra

variable {p : ℕ} [hp : Fact p.Prime] {a d : ℕ} {z : ℂ_[p]}

theorem value_expand (ha : a ≠ 0) (F : PowerSeries ℤ_[p]) (z : ℂ_[p]) :
    value (expand a ha F) z = value F (z ^ a) := by
  have hi : Function.Injective (fun n : ℕ => a * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h
  have hs : Function.support (fun i => embed (coeff i (expand a ha F)) * z ^ i) ⊆
      Set.range (fun n : ℕ => a * n) := by
    intro i hi'
    have hdiv : a ∣ i := by
      by_contra h
      apply hi'
      change embed (coeff i (expand a ha F)) * z ^ i = 0
      rw [coeff_expand_of_not_dvd a ha F h, map_zero, zero_mul]
    exact ⟨i / a, Nat.mul_div_cancel' hdiv⟩
  unfold value
  rw [← hi.tsum_eq hs]
  exact tsum_congr fun n => by rw [coeff_expand_mul, pow_mul]

private theorem prod_power_roots (hc : Nat.Coprime a p)
    (hz0 : z ≠ 0) (f : ℂ_[p] → ℂ_[p]) :
    (∏ w ∈ Polynomial.nthRootsFinset p z, f (w ^ a)) =
      ∏ w ∈ Polynomial.nthRootsFinset p (z ^ a), f w := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq z hp.out.pos
  have hζ' := hζ.pow_of_coprime a hc
  have hu' : (u ^ a) ^ p = z ^ a := by rw [pow_right_comm, hu]
  simp only [Finset.prod_eq_multiset_prod, Polynomial.nthRootsFinset_def, Multiset.toFinset_val]
  rw [(hζ.nthRoots_nodup hz0).dedup, (hζ'.nthRoots_nodup (pow_ne_zero a hz0)).dedup,
    hζ.nthRoots_eq hu, hζ'.nthRoots_eq hu', Multiset.map_map, Multiset.map_map]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun j _ => ?_
  change f ((ζ ^ j * u) ^ a) = f ((ζ ^ a) ^ j * u ^ a)
  rw [mul_pow, pow_right_comm ζ j a]

theorem norm_expand (ha : 0 < a) (hc : Nat.Coprime a p) (F : PowerSeries ℤ_[p]) :
    formalNorm p (expand a ha.ne' F) = expand a ha.ne' (formalNorm p F) := by
  apply ext_disk
  intro z hz hz0
  have hza : ‖z ^ a‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz ha.ne'
  rw [eval_formalNorm_eq_prod hz hz0 hp.out.ne_zero]
  change _ = value (expand a ha.ne' (formalNorm p F)) z
  rw [value_expand]
  change _ = evalHom hza (formalNorm p F)
  rw [eval_formalNorm_eq_prod hza (pow_ne_zero a hz0) hp.out.ne_zero]
  simpa only [value_expand] using prod_power_roots hc hz0 (value F)

theorem coleman_branch (ha : 0 < a) (hd : 0 < d) (hc : Nat.Coprime a p)
    (F : PowerSeries ℤ_[p]) :
    coleman (branch a d F) = branch a d (coleman F) := by
  apply norm_unique (norm_fixed _)
  · unfold branch
    rw [dite_eq_right ha.ne', norm_expand ha hc, norm_tower hd hp.out.pos, mul_comm d p,
      ← norm_tower hp.out.pos hd, norm_fixed]
  · apply redExpand_dvd
    unfold redExpand
    rw [RingHom.comp_apply, map_sub, coleman_mod, map_branch, map_branch, coleman_mod,
      sub_self, map_zero]

theorem coleman_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℤ_[p]) :
    coleman (∏ i ∈ s, F i) = ∏ i ∈ s, coleman (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, coleman_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, coleman_mul, ih]

theorem coleman_heckeSeries (n : ℕ) (F : PowerSeries ℤ_[p]) :
    coleman (heckeSeries p n F) = heckeSeries p n (coleman F) := by
  unfold heckeSeries
  rw [coleman_prod]
  refine Finset.prod_congr rfl fun a ha => ?_
  obtain ⟨haN, hpa⟩ := Finset.mem_filter.mp ha
  have hdvd := Nat.dvd_of_mem_divisors haN
  have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hpos
  exact coleman_branch hpos hd (hp.out.coprime_iff_not_dvd.mpr hpa).symm F

end ColemanLog

end
end ColemanLogTransform

section ColemanLogNorm

/-!
For dlog G the local trace of primitives also follows by taking the
logarithm of the finite root product. This gives both the norm identity
and compatibility with the coefficient convention of equation (7).
-/

noncomputable section

open PowerSeries YapNorm

namespace ColemanLog

variable {p : ℕ} [hp : Fact p.Prime] {G H : PowerSeries ℤ_[p]} {z : ℂ_[p]}

theorem sum_logPrimitive_roots {d : ℕ} (hd : 0 < d) (hG : constantCoeff G = 1)
    (hz : ‖z‖ < 1) :
    (∑ w ∈ Polynomial.nthRootsFinset d z, logPrimitive G w) =
      logPrimitive (formalNorm d G) z := by
  by_cases hz0 : z = 0
  · subst z
    rw [logPrimitive_zero]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw0 : w = 0 := eq_zero_of_pow_eq_zero ((Polynomial.mem_nthRootsFinset hd _).mp hw)
    rw [hw0, logPrimitive_zero]
  have hn : constantCoeff (formalNorm d G) = 1 := by
    rw [constantCoeff_formalNorm hd.ne', hG, one_pow]
  have he : value (formalNorm d G) z =
      ∏ w ∈ Polynomial.nthRootsFinset d z, value G w :=
    eval_formalNorm_eq_prod hz hz0 hd.ne' G
  have h := hasLog_value hn hz
  rw [he] at h
  exact (HasLog.prod _ (value G) (logPrimitive G)
    (fun _ hw => hasLog_value hG (root_lt_one hz hd hw))).unique h

theorem sum_logPrimitive_fixed (hG : constantCoeff G = 1) (hfix : formalNorm p G = G)
    (hz : ‖z‖ < 1) :
    (∑ w ∈ Polynomial.nthRootsFinset p z, logPrimitive G w) = logPrimitive G z := by
  rw [sum_logPrimitive_roots hp.out.pos hG hz, hfix]

def heckeProduct (q n : ℕ) (G : PowerSeries ℤ_[p]) (z : ℂ_[p]) : ℂ_[p] :=
  ∏ a ∈ (n + 1).divisors.filter (fun a => ¬ q ∣ a),
    ∏ w ∈ Polynomial.nthRootsFinset ((n + 1) / a) (z ^ a), value G w

theorem hasLog_heckeProduct (q n : ℕ) (hG : constantCoeff G = 1) (hz : ‖z‖ < 1) :
    HasLog (heckeProduct q n G z) (primitive (hecke q (coeffs (logDerivative G)) n) z) := by
  rw [← sum_primitive_hecke q n (norm_coeffs_le_one (logDerivative G)) hz]
  unfold heckeProduct
  refine HasLog.prod _ _ _ fun a ha => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
  have ha0 := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) ha0
  have hza : ‖z ^ a‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz ha0.ne'
  exact HasLog.prod _ _ _ fun w hw => hasLog_value hG (root_lt_one hza hd hw)

/-- A normalized series representing the multiplicative transform has
the same primitive as the additive Hecke transform of the differential. -/
theorem logPrimitive_eq_hecke (q n : ℕ) (hG : constantCoeff G = 1)
    (hH : constantCoeff H = 1) (hz : ‖z‖ < 1) (he : value H z = heckeProduct q n G z) :
    logPrimitive H z = primitive (hecke q (coeffs (logDerivative G)) n) z := by
  have h := hasLog_value hH hz
  rw [he] at h
  exact h.unique (hasLog_heckeProduct q n hG hz)

end ColemanLog

end
end ColemanLogNorm

section ColemanLogUnique

/-!
Recover the differential from the values of its primitive. Restrict
to p times the closed unit disk and apply Strassmann's theorem there.
-/

noncomputable section

open PowerSeries YapNorm

namespace ColemanLog

variable {p : ℕ} [hp : Fact p.Prime]

theorem primitive_ext {a b : ℕ → ℂ_[p]} {A B : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ A) (hb : ∀ i, ‖b i‖ ≤ B)
    (h : ∀ z : ℂ_[p], ‖z‖ < 1 → z ≠ 0 → primitive a z = primitive b z) :
    a = b := by
  let t : ℂ_[p] := p
  have ht : ‖t‖ < 1 := norm_prime_lt_one p
  have ht0 : t ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let f : ℕ → ℂ_[p] := fun n => term a t n - term b t n
  have hf : Summable f := (summable_term ha ht).sub (summable_term hb ht)
  have hzero (v : ℂ_[p]) (hv : ‖v‖ ≤ 1) (hv0 : v ≠ 0) :
      (∑' n, f n * v ^ n) = 0 := by
    have htv : ‖t * v‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt ht
    apply mul_left_cancel₀ hv0
    calc
      _ = primitive a (t * v) - primitive b (t * v) := by
        unfold primitive
        rw [← tsum_mul_left, ← (summable_term ha htv).tsum_sub (summable_term hb htv)]
        refine tsum_congr fun n => ?_
        simp only [f, term, mul_pow, pow_succ, div_eq_mul_inv]
        ring
      _ = v * 0 := by rw [h _ htv (mul_ne_zero ht0 hv0), sub_self, mul_zero]
  have hf0 : f = 0 := by
    by_contra hne
    have hfin := TateCurvesTheta.Strassmann.finite_zeros hf hne
    let g : ℕ → ℂ_[p] := fun n => ((n + 1 : ℕ) : ℂ_[p])
    have hg : Function.Injective g := fun _ _ he =>
      Nat.succ.inj (Nat.cast_injective (R := ℂ_[p]) he)
    apply Set.infinite_range_of_injective hg
    apply hfin.subset
    rintro _ ⟨n, rfl⟩
    have hn : ‖g n‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ (n + 1)
    exact ⟨hn, hzero _ hn (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
  funext n
  have hn : (n : ℂ_[p]) + 1 ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have he : term a t n - term b t n = 0 := congrFun hf0 n
  rw [sub_eq_zero, term, term, div_left_inj₀ hn, mul_left_inj' (pow_ne_zero _ ht0)] at he
  exact he

variable {G H : PowerSeries ℤ_[p]}

/-- Coefficient form of the norm trace, over the original integral ring. -/
theorem logDerivative_norm_coeff {d : ℕ} (hd : 0 < d) (hG : constantCoeff G = 1) (i : ℕ) :
    coeff i (logDerivative (formalNorm d G)) = coeff (d * (i + 1) - 1) (logDerivative G) := by
  have he : coeffs (logDerivative (formalNorm d G)) = traceCoeff d (coeffs (logDerivative G)) := by
    apply primitive_ext (norm_coeffs_le_one (logDerivative (formalNorm d G)))
      (traceCoeff_bound (norm_coeffs_le_one (logDerivative G)) d)
    intro z hz _
    exact (sum_logPrimitive_roots hd hG hz).symm.trans
      (sum_primitive_roots hd (norm_coeffs_le_one (logDerivative G)) hz)
  apply PadicInt.coe_inj.mp
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  exact congrFun he i

theorem logDerivative_hecke (q n : ℕ) (hG : constantCoeff G = 1)
    (hH : constantCoeff H = 1)
    (he : ∀ z : ℂ_[p], ‖z‖ < 1 → z ≠ 0 → value H z = heckeProduct q n G z) :
    coeffs (logDerivative H) = hecke q (coeffs (logDerivative G)) n := by
  apply primitive_ext (norm_coeffs_le_one (logDerivative H))
    (hecke_bound q n (norm_coeffs_le_one (logDerivative G)))
  exact fun z hz hz0 => logPrimitive_eq_hecke q n hG hH hz (he z hz hz0)

end ColemanLog

end
end ColemanLogUnique
