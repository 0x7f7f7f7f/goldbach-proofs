import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.DistributionModOneBasics
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.ModOne
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.AddCircleWeyl
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.VanDerCorput
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.IntegralCriterion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
CC0 1.0 Universal. https://creativecommons.org/publicdomain/zero/1.0/
Adapted from rwst/Pisot-Cantor-61 at a464f1cd3c8d14229a2f1d7881773987446d0df0
BertinPisot/UniformDistribution.lean
-/

namespace Bertin

open Filter MeasureTheory
open scoped Topology

open Classical in

noncomputable def countModOne (x : ℕ → ℝ) (a b : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => ε (x n) ∈ Set.Ico a b)).card

def UniformlyDistributedModOne (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, -(1/2) ≤ a → a < b → b ≤ 1/2 →
    Tendsto (fun N : ℕ => (countModOne x a b N : ℝ) / N) atTop (𝓝 (b - a))

theorem countModOne_le (x : ℕ → ℝ) (a b : ℝ) (N : ℕ) : countModOne x a b N ≤ N := by
  rw [countModOne]
  calc ((Finset.range N).filter (fun n => ε (x n) ∈ Set.Ico a b)).card
      ≤ (Finset.range N).card := Finset.card_filter_le _ _
    _ = N := Finset.card_range N

def IsRiemannIntegrableOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∃ C, ∀ t ∈ s, |f t| ≤ C) ∧ volume {t ∈ s | ¬ ContinuousAt f t} = 0

def IntegralCriterion (x : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, IsRiemannIntegrableOn f (Set.Icc (-(1/2) : ℝ) (1/2)) →
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f (ε (x n))) / N) atTop
      (𝓝 (∫ t in (-(1/2) : ℝ)..(1/2), f t))

theorem uniformlyDistributedModOne_of_integralCriterion (x : ℕ → ℝ)
    (h : IntegralCriterion x) : UniformlyDistributedModOne x := by
  intro a b ha hab hb
  set g : ℝ → ℝ := Set.indicator (Set.Ico a b) (fun _ => 1) with hg

  have hRI : IsRiemannIntegrableOn g (Set.Icc (-(1/2) : ℝ) (1/2)) := by
    refine ⟨⟨1, fun t _ => by rw [hg, Set.indicator_apply]; split <;> simp⟩, ?_⟩
    have hsub : {t ∈ Set.Icc (-(1/2) : ℝ) (1/2) | ¬ ContinuousAt g t} ⊆ ({a, b} : Set ℝ) := by
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      have hc0 : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t := continuousAt_const
      have hc1 : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t := continuousAt_const
      rcases lt_trichotomy t a with hta | hta | hta
      · refine absurd ?_ ht.2; rw [hg]; refine hc0.congr ?_
        filter_upwards [Iio_mem_nhds hta] with s hs
        rw [Set.indicator_apply, ite_eq_right (fun hm => absurd hm.1 (not_le.mpr hs))]
      · exact Set.mem_insert_iff.mpr (Or.inl hta)
      · rcases lt_trichotomy t b with htb | htb | htb
        · refine absurd ?_ ht.2; rw [hg]; refine hc1.congr ?_
          filter_upwards [Ioo_mem_nhds hta htb] with s hs
          rw [Set.indicator_apply, ite_eq_left ⟨hs.1.le, hs.2⟩]
        · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr htb))
        · refine absurd ?_ ht.2; rw [hg]; refine hc0.congr ?_
          filter_upwards [Ioi_mem_nhds htb] with s hs
          rw [Set.indicator_apply, ite_eq_right (fun hm => absurd hm.2 (not_lt.mpr hs.le))]
    exact measure_mono_null hsub (((Set.finite_singleton b).insert a).measure_zero volume)
  have hcrit := h g hRI

  have hint : (∫ t in (-(1/2) : ℝ)..(1/2), g t) = b - a := by
    have hvol : volume (Set.Ioc (-(1/2) : ℝ) (1/2) ∩ Set.Ico a b) = ENNReal.ofReal (b - a) := by
      apply le_antisymm
      · calc volume (Set.Ioc (-(1/2) : ℝ) (1/2) ∩ Set.Ico a b)
            ≤ volume (Set.Icc a b) := measure_mono (fun t ht => Set.Ico_subset_Icc_self ht.2)
          _ = ENNReal.ofReal (b - a) := Real.volume_Icc
      · calc ENNReal.ofReal (b - a) = volume (Set.Ioo a b) := (Real.volume_Ioo).symm
          _ ≤ volume (Set.Ioc (-(1/2) : ℝ) (1/2) ∩ Set.Ico a b) :=
              measure_mono (fun t ht => ⟨Set.mem_Ioc.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,
                Set.Ioo_subset_Ico_self ht⟩)
    rw [hg, intervalIntegral.integral_of_le (by linarith : (-(1/2) : ℝ) ≤ 1/2),
      setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hvol, ENNReal.toReal_ofReal (by linarith)]
  rw [hint] at hcrit

  have hsum : ∀ N : ℕ, (∑ n ∈ Finset.range N, g (ε (x n))) = (countModOne x a b N : ℝ) := by
    intro N
    simp only [hg, Set.indicator_apply, countModOne]
    rw [Finset.sum_boole]
  simp_rw [hsum] at hcrit
  exact hcrit

theorem integralCriterion_of_uniformlyDistributedModOne (x : ℕ → ℝ)
    (h : UniformlyDistributedModOne x) : IntegralCriterion x := by
  intro f hf
  obtain ⟨hbdd, hae⟩ := hf

  have hH : ∀ a b : ℝ, -(1/2) ≤ a → a < b → b ≤ 1/2 →
      Tendsto (fun N => (∑ m ∈ Finset.range N,
        (Set.Ico a b).indicator (fun _ => (1:ℝ)) (ε (x m))) / N) atTop
        (𝓝 ((b - a) / (1/2 - -(1/2)))) := by
    intro a b ha hab hb
    have hcount : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, (Set.Ico a b).indicator (fun _ => (1:ℝ)) (ε (x m)))
          = (countModOne x a b N : ℝ) := by
      intro N; simp only [Set.indicator_apply, countModOne]; rw [Finset.sum_boole]
    simp_rw [hcount]
    rw [show (b - a) / (1/2 - -(1/2)) = b - a by norm_num]
    exact h a b ha hab hb
  have key := tendsto_average_of_indicator_equidistributed (c := -(1/2)) (d := 1/2)
    (by norm_num) hbdd hae (fun n => ε (x n)) (fun n => ε_mem_Ico (x n)) hH

  have hconv : ∫ t in (-(1/2):ℝ)..(1/2), f t
      = (∫ t in Set.Icc (-(1/2):ℝ) (1/2), f t) / (1/2 - -(1/2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    norm_num
  rw [hconv]
  exact key

theorem uniformlyDistributedModOne_iff_integralCriterion (x : ℕ → ℝ) :
    UniformlyDistributedModOne x ↔ IntegralCriterion x :=
  ⟨integralCriterion_of_uniformlyDistributedModOne x,
    uniformlyDistributedModOne_of_integralCriterion x⟩

noncomputable def epsRangeIndicator (x : ℕ → ℝ) : ℝ → ℝ :=
  (Set.range fun m => ε (x m)).indicator (fun _ => 1)

theorem integrableOn_epsRangeIndicator (x : ℕ → ℝ) :
    IntegrableOn (epsRangeIndicator x) (Set.Icc (-(1/2) : ℝ) (1/2)) := by
  have hfin : volume (Set.Icc (-(1/2) : ℝ) (1/2)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rw [epsRangeIndicator]
  exact (integrableOn_const hfin).indicator (Set.countable_range _).measurableSet

theorem integral_epsRangeIndicator_eq_zero (x : ℕ → ℝ) :
    ∫ t in (-(1/2) : ℝ)..(1/2), epsRangeIndicator x t = 0 := by
  have hnull : volume (Set.range fun m => ε (x m)) = 0 :=
    (Set.countable_range _).measure_zero volume
  rw [epsRangeIndicator, intervalIntegral.integral_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2),
      setIntegral_indicator (Set.countable_range _).measurableSet, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, measure_mono_null Set.inter_subset_right hnull, ENNReal.toReal_zero]

theorem average_epsRangeIndicator_eq_one (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Finset.range N, epsRangeIndicator x (ε (x n))) / N = 1 := by
  have hone : ∀ n, epsRangeIndicator x (ε (x n)) = 1 := fun n => by
    rw [epsRangeIndicator]; exact Set.indicator_of_mem (Set.mem_range_self n) _
  simp only [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [div_self (by exact_mod_cast hN.ne')]

private theorem isRiemann_trig {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t, |g t| ≤ 1) :
    IsRiemannIntegrableOn g (Set.Icc (-(1/2) : ℝ) (1/2)) := by
  refine ⟨⟨1, fun t _ => hb t⟩, ?_⟩
  have hempty : {t ∈ Set.Icc (-(1/2) : ℝ) (1/2) | ¬ ContinuousAt g t} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; exact fun t ht => ht.2 hg.continuousAt
  rw [hempty, measure_empty]

private theorem integral_cos_eq_zero (h : ℤ) (hh : h ≠ 0) :
    ∫ t in (-(1/2) : ℝ)..(1/2), Real.cos (2 * Real.pi * h * t) = 0 := by
  have hne : (2 * Real.pi * (h : ℝ)) ≠ 0 := by
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    positivity
  have hderiv : ∀ t ∈ Set.uIcc (-(1/2) : ℝ) (1/2),
      HasDerivAt (fun t => Real.sin (2 * Real.pi * h * t) / (2 * Real.pi * h))
        (Real.cos (2 * Real.pi * h * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (h : ℝ) * t) (2 * Real.pi * h) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ))
    have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * h * t)).comp t h1).div_const (2 * Real.pi * h)
    rw [mul_div_assoc, div_self hne, mul_one] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _)]
  have e1 : (2 * Real.pi * (h : ℝ) * (1/2)) = ((h : ℤ) : ℝ) * Real.pi := by ring
  have e2 : (2 * Real.pi * (h : ℝ) * (-(1/2))) = ((-h : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [e1, e2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]; simp

private theorem integral_sin_eq_zero (h : ℤ) (hh : h ≠ 0) :
    ∫ t in (-(1/2) : ℝ)..(1/2), Real.sin (2 * Real.pi * h * t) = 0 := by
  have hne : (2 * Real.pi * (h : ℝ)) ≠ 0 := by
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    positivity
  have hderiv : ∀ t ∈ Set.uIcc (-(1/2) : ℝ) (1/2),
      HasDerivAt (fun t => -Real.cos (2 * Real.pi * h * t) / (2 * Real.pi * h))
        (Real.sin (2 * Real.pi * h * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (h : ℝ) * t) (2 * Real.pi * h) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ))
    have h2 := (((Real.hasDerivAt_cos (2 * Real.pi * h * t)).comp t h1).neg).div_const
      (2 * Real.pi * h)
    rw [show -(-Real.sin (2 * Real.pi * h * t) * (2 * Real.pi * h)) / (2 * Real.pi * h)
        = Real.sin (2 * Real.pi * h * t) * (2 * Real.pi * h) / (2 * Real.pi * h) by ring,
      mul_div_assoc, div_self hne, mul_one] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _)]
  have e1 : (2 * Real.pi * (h : ℝ) * (1/2)) = ((h : ℤ) : ℝ) * Real.pi := by ring
  have e2 : (2 * Real.pi * (h : ℝ) * (-(1/2))) = -(((h : ℤ) : ℝ) * Real.pi) := by ring
  rw [e1, e2, Real.cos_neg]; ring

private theorem weyl_term (h : ℤ) (z e : ℝ) (k : ℤ) (hz : z = (k : ℝ) + e) :
    Complex.exp (2 * Real.pi * Complex.I * h * z)
      = ↑(Real.cos (2 * Real.pi * h * e)) + ↑(Real.sin (2 * Real.pi * h * e)) * Complex.I := by
  have hsplit : (2 * Real.pi * Complex.I * h * z : ℂ)
      = (↑(h * k) * (2 * ↑Real.pi * Complex.I)) + ↑(2 * Real.pi * (h : ℝ) * e) * Complex.I := by
    rw [hz]; push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]

theorem weylCriterion_of_uniformlyDistributedModOne (x : ℕ → ℝ)
    (h : UniformlyDistributedModOne x) : WeylCriterion x := by
  intro m hm
  have hcrit := integralCriterion_of_uniformlyDistributedModOne x h
  have hcos := hcrit (fun t => Real.cos (2 * Real.pi * m * t))
    (isRiemann_trig (by fun_prop) (fun t => Real.abs_cos_le_one _))
  have hsin := hcrit (fun t => Real.sin (2 * Real.pi * m * t))
    (isRiemann_trig (by fun_prop) (fun t => Real.abs_sin_le_one _))
  rw [integral_cos_eq_zero m hm] at hcos
  rw [integral_sin_eq_zero m hm] at hsin
  have hrw : ∀ N : ℕ, (∑ n ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * m * x n)) / N
      = Complex.ofReal ((∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * m * ε (x n))) / (N : ℝ))
        + Complex.ofReal ((∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * m * ε (x n))) / (N : ℝ))
          * Complex.I := by
    intro N
    rw [Finset.sum_congr rfl (fun n _ =>
          weyl_term m (x n) (ε (x n)) (round (x n)) (self_eq_round_add_ε (x n))),
        Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast; ring
  rw [tendsto_congr hrw]
  have ha : Tendsto (fun N : ℕ => Complex.ofReal
      ((∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * m * ε (x n))) / (N : ℝ))) atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hcos
    rwa [Complex.ofReal_zero] at hc
  have hb : Tendsto (fun N : ℕ => Complex.ofReal
      ((∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * m * ε (x n))) / (N : ℝ))) atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hsin
    rwa [Complex.ofReal_zero] at hc
  simpa using ha.add (hb.mul_const Complex.I)

private theorem norm_coe_le_abs_sub_int (y : ℝ) (k : ℤ) :
    ‖((y : ℝ) : AddCircle (1 : ℝ))‖ ≤ |y - (k : ℝ)| := by
  rw [UnitAddCircle.norm_eq]
  rcases eq_or_ne k (round y) with rfl | hk
  · exact le_rfl
  · have h1 : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
    have h2 : (1 : ℝ) ≤ |(k : ℝ) - (round y : ℝ)| := by
      have hz : (1 : ℤ) ≤ |k - round y| := Int.one_le_abs (sub_ne_zero.mpr hk)
      have hc : ((|k - round y| : ℤ) : ℝ) = |(k : ℝ) - (round y : ℝ)| := by
        rw [Int.cast_abs]; congr 1; push_cast; ring
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|k - round y| : ℤ) : ℝ) := by exact_mod_cast hz
        _ = _ := hc
    have h3 : |(k : ℝ) - (round y : ℝ)| ≤ |(k : ℝ) - y| + |y - (round y : ℝ)| := abs_sub_le _ _ _
    have h4 : |(k : ℝ) - y| = |y - (k : ℝ)| := abs_sub_comm _ _
    linarith

private theorem circ_dist_le_of_mem {a b y : ℝ} (hy : ε y ∈ Set.Ico a b) :
    ‖((y : ℝ) : AddCircle (1 : ℝ)) - (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ))‖ ≤ (b - a) / 2 := by
  rw [← QuotientAddGroup.mk_sub]
  refine le_trans (norm_coe_le_abs_sub_int (y - (a + b) / 2) (round y)) ?_
  have he : y - (a + b) / 2 - (round y : ℝ) = ε y - (a + b) / 2 := by rw [ε]; ring
  rw [Set.mem_Ico] at hy
  rw [he, abs_le]
  constructor <;> linarith [hy.1, hy.2]

private theorem mem_of_circ_dist_lt {a b y : ℝ} (ha : -(1/2) ≤ a) (hb : b ≤ 1/2)
    (h : ‖((y : ℝ) : AddCircle (1 : ℝ)) - (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ))‖
      < (b - a) / 2) : ε y ∈ Set.Ico a b := by
  rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at h
  have h2 := abs_lt.mp h

  have hmem : y - ((round (y - (a + b) / 2) : ℤ) : ℝ) ∈ Set.Ico (-(1/2) : ℝ) (1/2) := by
    rw [Set.mem_Ico]
    constructor <;> linarith [h2.1, h2.2]
  have hround : round (y - (a + b) / 2) = round y :=
    (existsUnique_intPart y).unique hmem (by simpa [ε] using ε_mem_Ico y)
  rw [Set.mem_Ico, ε, ← hround]
  constructor <;> linarith [h2.1, h2.2]

theorem uniformlyDistributedModOne_of_weylCriterion (x : ℕ → ℝ)
    (h : WeylCriterion x) : UniformlyDistributedModOne x := by
  classical
  intro a b ha hab hb
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  set η : ℝ := min (δ / 8) ((b - a) / 4) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ δ / 8 := min_le_left _ _
  have hη2 : η ≤ (b - a) / 4 := min_le_right _ _
  set c : AddCircle (1 : ℝ) := (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ)) with hc

  have hup := tendsto_average_of_weylSums h (circBump c ((b - a) / 2 + η) η)
  have hlo := tendsto_average_of_weylSums h (circBump c ((b - a) / 2) η)

  have hIup : (∫ z, circBump c ((b - a) / 2 + η) η z
        ∂(AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) ≤ (b - a) + 2 * η :=
    le_trans (integral_circBump_le c (by linarith) hη0)
      (le_trans (min_le_right _ _) (by linarith))
  have hIlo : (b - a) - 2 * η ≤ ∫ z, circBump c ((b - a) / 2) η z
        ∂(AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    le_trans (le_min (by linarith) (by linarith)) (le_integral_circBump c hη0 (by linarith))

  have hcount : ∀ N : ℕ, (countModOne x a b N : ℝ)
      = ∑ n ∈ Finset.range N, (if ε (x n) ∈ Set.Ico a b then (1 : ℝ) else 0) := by
    intro N; rw [Finset.sum_boole, countModOne]

  have hupper : ∀ N : ℕ, (countModOne x a b N : ℝ)
      ≤ ∑ n ∈ Finset.range N,
          circBump c ((b - a) / 2 + η) η ((x n : ℝ) : AddCircle (1 : ℝ)) := by
    intro N
    rw [hcount N]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hmem : ε (x n) ∈ Set.Ico a b
    · have hd := circ_dist_le_of_mem (a := a) (b := b) hmem
      rw [ite_eq_left hmem, circBump_eq_one hη0 (by rw [hc]; linarith)]
    · rw [ite_eq_right hmem]; exact circBump_nonneg
  have hlower : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, circBump c ((b - a) / 2) η ((x n : ℝ) : AddCircle (1 : ℝ)))
        ≤ (countModOne x a b N : ℝ) := by
    intro N
    rw [hcount N]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hmem : ε (x n) ∈ Set.Ico a b
    · rw [ite_eq_left hmem]; exact circBump_le_one
    · rw [ite_eq_right hmem]
      refine le_of_eq (circBump_eq_zero hη0 ?_)
      by_contra hlt
      refine hmem (mem_of_circ_dist_lt ha hb ?_)
      rw [← hc]; exact not_le.mp hlt

  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hup (δ / 8) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlo (δ / 8) (by linarith)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  have hNn : (0 : ℝ) ≤ 1 / N := by positivity
  have key : ∀ u v : ℝ, u ≤ v → u / N ≤ v / N := by
    intro u v huv
    rw [div_eq_mul_one_div u, div_eq_mul_one_div v]
    exact mul_le_mul_of_nonneg_right huv hNn
  have hdiv1 := key _ _ (hupper N)
  have hdiv2 := key _ _ (hlower N)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem uniformlyDistributedModOne_iff_weylCriterion (x : ℕ → ℝ) :
    UniformlyDistributedModOne x ↔ WeylCriterion x :=
  ⟨weylCriterion_of_uniformlyDistributedModOne x, uniformlyDistributedModOne_of_weylCriterion x⟩

end Bertin
