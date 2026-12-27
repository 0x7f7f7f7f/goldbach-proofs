import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.ModOne
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.AddCircleWeyl
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.ModOneEquivalence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.VanDerCorput
/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
CC0 1.0 Universal. https://creativecommons.org/publicdomain/zero/1.0/
Adapted from rwst/Pisot-Cantor-61 at a464f1cd3c8d14229a2f1d7881773987446d0df0
Bugeaud/Chapter1.lean
-/

namespace Bugeaud

open Filter Topology

def ContinuousPeriodicCriterion (x : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f (x n)) / N) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, f t))

theorem weylCriterion_of_continuousPeriodicCriterion (x : ℕ → ℝ)
    (h : ContinuousPeriodicCriterion x) : WeylCriterion x := by
  intro m hm
  have hcont : Continuous (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * m * t)) := by
    fun_prop
  have hper : Function.Periodic (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * m * t)) 1 := by
    intro t
    simp only [Complex.ofReal_add, Complex.ofReal_one]
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t : ℂ) + 1))
          = (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ))
            + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
       Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint : (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * t)) = 0 := by
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm']
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ))
            = (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hexp0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((0 : ℝ) : ℂ)) = 0 by push_cast; ring,
        Complex.exp_zero]
    rw [hexp1, hexp0]; ring
  have hap := h _ hcont hper
  rwa [hint] at hap

theorem continuousPeriodicCriterion_of_weylCriterion (x : ℕ → ℝ)
    (h : WeylCriterion x) : ContinuousPeriodicCriterion x := by
  intro f hcont hper

  set F : C(AddCircle (1 : ℝ), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩ with hF
  have hFcoe : ∀ t : ℝ, F ((t : ℝ) : AddCircle (1 : ℝ)) = f t := fun t => hper.lift_coe t

  have hint : (∫ z, F z ∂(AddCircle.haarAddCircle :
      MeasureTheory.Measure (AddCircle (1 : ℝ)))) = ∫ t in (0 : ℝ)..1, f t := by
    rw [haarAddCircle_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun z => F z),
      zero_add]
    exact intervalIntegral.integral_congr fun t _ => hFcoe t
  have key := tendsto_average_complex_of_weylSums (x := x) h F
  rw [hint] at key

  exact key.congr fun N => by congr 1

theorem theorem_1_2 (x : ℕ → ℝ) :
    IsEquidistributedModuloOne x ↔ ContinuousPeriodicCriterion x := by
  constructor
  · intro hud
    refine continuousPeriodicCriterion_of_weylCriterion x ?_
    exact Bertin.weylCriterion_of_uniformlyDistributedModOne x
      ((Bertin.uniformlyDistributedModOne_iff_isEquidistributedModuloOne x).mpr hud)
  · intro hcp
    refine (Bertin.uniformlyDistributedModOne_iff_isEquidistributedModuloOne x).mp ?_
    exact Bertin.uniformlyDistributedModOne_of_weylCriterion x
      (weylCriterion_of_continuousPeriodicCriterion x hcp)

theorem theorem_1_2_weyl (x : ℕ → ℝ) :
    IsEquidistributedModuloOne x ↔ WeylCriterion x := by
  constructor
  · intro hud
    exact weylCriterion_of_continuousPeriodicCriterion x ((theorem_1_2 x).mp hud)
  · intro hw
    exact (theorem_1_2 x).mpr (continuousPeriodicCriterion_of_weylCriterion x hw)

theorem vanDerCorput_lemma_1_5 (a N : ℕ) (ha : 0 < a) (_hN : 0 < N) (u : ℕ → ℂ)
    (L : ℕ) (hL : 1 ≤ a * L) (hLN : a * L ≤ N) :
    (L : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, u n‖ ^ 2 ≤
      (L : ℝ) * ((N : ℝ) + (a : ℝ) * ((L : ℝ) - 1)) * ∑ n ∈ Finset.Icc 1 N, ‖u n‖ ^ 2
      + 2 * ((N : ℝ) + (a : ℝ) * ((L : ℝ) - 1)) *
        ∑ ℓ ∈ Finset.Icc 1 (L - 1), ((L : ℝ) - (ℓ : ℝ)) *
          (∑ n ∈ Finset.Icc 1 (N - a * ℓ), u n * (starRingEnd ℂ) (u (n + a * ℓ))).re :=
  vanDerCorput_fundamental_inequality a N ha u L hL hLN

end Bugeaud
