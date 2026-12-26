import Mathlib
import Conjectures.Bsd.ClosureHwDScaleOrbit

/- Source isolation for eps over sqrt cover
on the scaling orbit.  The scaled eps ratio,
the D ratio and the termination price all
agree with the originals up to sqrt 2, total
weight and Q are unchanged, and a bm cap K
is preserved.  A lower bound must come from
outside the orbit; uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwEpsRatioOrbitIsolation :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε r : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < r → r ≤ 1 → ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧ (L'.slot j).ℓ = r * (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ (∀ i : I, r * ε ≤ (L'.slot (i, false)).ℓ) ∧ (∑ j, (L'.slot j).b * (L'.slot j).m) = (∑ j, (L.slot j).b * (L.slot j).m) ∧ (∑ j, ((L'.slot j).b * (L'.slot j).m) ^ 2) = (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) = r * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L'.slot j).ℓ * (L'.slot j).b * (L'.slot j).m) = r * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧ (r ^ 2 / 2) * L.cover ≤ L'.cover ∧ L'.cover ≤ (2 * r ^ 2) * L.cover ∧ (0 < L.cover → (1 / Real.sqrt 2) * (ε / Real.sqrt L.cover) ≤ (r * ε) / Real.sqrt L'.cover ∧ (r * ε) / Real.sqrt L'.cover ≤ Real.sqrt 2 * (ε / Real.sqrt L.cover) ∧ (1 / Real.sqrt 2) * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover) ≤ (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) / Real.sqrt L'.cover ∧ (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) / Real.sqrt L'.cover ≤ Real.sqrt 2 * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover)) ∧ (∀ K : ℝ, (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → ∀ j : I × Bool, (L'.slot j).b * (L'.slot j).m ≤ K) ∧ (1 / Real.sqrt 2) * ((12 / ε) * Real.sqrt (2 * L.cover)) ≤ (12 / (r * ε)) * Real.sqrt (2 * L'.cover) ∧ (12 / (r * ε)) * Real.sqrt (2 * L'.cover) ≤ Real.sqrt 2 * ((12 / ε) * Real.sqrt (2 * L.cover))) := by
  intro I E _ _ S L hL ε r hε hge hr hr1
  obtain ⟨L', hlegal, hd, hret, hslots, hD, hW, hQ, hE, -,
    hcov_lo, hcov_hi, hratioD, -⟩ :=
    (Conjectures.Bsd.ClosureHwDScaleOrbit L hL).1 r hr hr1
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_pos.mpr (by norm_num)
  have hsqrt'_lo : r / Real.sqrt 2 * Real.sqrt L.cover ≤
      Real.sqrt L'.cover := by
    have h1 : Real.sqrt ((r ^ 2 / 2) * L.cover) ≤
        Real.sqrt L'.cover := Real.sqrt_le_sqrt hcov_lo
    have h2 : Real.sqrt ((r ^ 2 / 2) * L.cover) =
        r / Real.sqrt 2 * Real.sqrt L.cover := by
      have heq : (r ^ 2 / 2) * L.cover =
          (r / Real.sqrt 2) ^ 2 * L.cover := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg hr.le hsqrt2_pos.le)]
    linarith only [h1, h2]
  have hsqrt'_hi : Real.sqrt L'.cover ≤
      Real.sqrt 2 * r * Real.sqrt L.cover := by
    have h1 : Real.sqrt L'.cover ≤
        Real.sqrt ((2 * r ^ 2) * L.cover) :=
      Real.sqrt_le_sqrt hcov_hi
    have h2 : Real.sqrt ((2 * r ^ 2) * L.cover) =
        Real.sqrt 2 * r * Real.sqrt L.cover := by
      have heq : (2 * r ^ 2) * L.cover =
          (Real.sqrt 2 * r) ^ 2 * L.cover := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg hsqrt2_pos.le hr.le)]
    linarith only [h1, h2]
  have hfalse : ∀ i : I, r * ε ≤ (L'.slot (i, false)).ℓ := by
    intro i
    have hℓ := (hslots (i, false)).2.1
    rw [hℓ]
    exact mul_le_mul_of_nonneg_left (hge i) hr.le
  have hratio : 0 < L.cover →
      (1 / Real.sqrt 2) * (ε / Real.sqrt L.cover) ≤
          (r * ε) / Real.sqrt L'.cover ∧
        (r * ε) / Real.sqrt L'.cover ≤
          Real.sqrt 2 * (ε / Real.sqrt L.cover) ∧
        (1 / Real.sqrt 2) *
            ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
              Real.sqrt L.cover) ≤
          (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) /
            Real.sqrt L'.cover ∧
        (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) /
            Real.sqrt L'.cover ≤
          Real.sqrt 2 *
            ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
              Real.sqrt L.cover) := by
    intro hcover
    have hsqrt_pos : (0 : ℝ) < Real.sqrt L.cover :=
      Real.sqrt_pos.mpr hcover
    have hsqrt_ne : Real.sqrt L.cover ≠ 0 := hsqrt_pos.ne'
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
    have hcover'_pos : (0 : ℝ) < L'.cover := by
      have h1 : (0 : ℝ) < (r ^ 2 / 2) * L.cover :=
        mul_pos (by positivity) hcover
      linarith only [h1, hcov_lo]
    have hsqrt'_pos : (0 : ℝ) < Real.sqrt L'.cover :=
      Real.sqrt_pos.mpr hcover'_pos
    have hε_ratio_nonneg : (0 : ℝ) ≤ ε / Real.sqrt L.cover :=
      div_nonneg hε.le hsqrt_pos.le
    have hupper : (r * ε) / Real.sqrt L'.cover ≤
        Real.sqrt 2 * (ε / Real.sqrt L.cover) := by
      rw [div_le_iff₀ hsqrt'_pos]
      have hcoef_nonneg : (0 : ℝ) ≤
          Real.sqrt 2 * (ε / Real.sqrt L.cover) :=
        mul_nonneg hsqrt2_pos.le hε_ratio_nonneg
      have h1 := mul_le_mul_of_nonneg_left hsqrt'_lo hcoef_nonneg
      have heq : Real.sqrt 2 * (ε / Real.sqrt L.cover) *
            (r / Real.sqrt 2 * Real.sqrt L.cover) = r * ε := by
        field_simp <;> ring
      linarith only [h1, heq]
    have hlower : (1 / Real.sqrt 2) * (ε / Real.sqrt L.cover) ≤
        (r * ε) / Real.sqrt L'.cover := by
      rw [le_div_iff₀ hsqrt'_pos]
      have hcoef_nonneg : (0 : ℝ) ≤
          (1 / Real.sqrt 2) * (ε / Real.sqrt L.cover) :=
        mul_nonneg (div_nonneg (by norm_num) hsqrt2_pos.le)
          hε_ratio_nonneg
      have h1 := mul_le_mul_of_nonneg_left hsqrt'_hi hcoef_nonneg
      have heq : (1 / Real.sqrt 2) * (ε / Real.sqrt L.cover) *
            (Real.sqrt 2 * r * Real.sqrt L.cover) = r * ε := by
        field_simp <;> ring
      linarith only [h1, heq]
    obtain ⟨hD_upper, hD_lower⟩ := hratioD hcover
    exact ⟨hlower, hupper, hD_lower, hD_upper⟩
  have hK : ∀ K : ℝ,
      (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) →
      ∀ j : I × Bool, (L'.slot j).b * (L'.slot j).m ≤ K := by
    intro K hcap j
    obtain ⟨-, -, hm, -, hb, -⟩ := hslots j
    rw [hb, hm]
    exact hcap j
  have hsqrt2cover : Real.sqrt (2 * L.cover) =
      Real.sqrt 2 * Real.sqrt L.cover :=
    Real.sqrt_mul (by norm_num) L.cover
  have hsqrt2cover' : Real.sqrt (2 * L'.cover) =
      Real.sqrt 2 * Real.sqrt L'.cover :=
    Real.sqrt_mul (by norm_num) L'.cover
  have hr_ne : r ≠ 0 := hr.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hprice_coeff_pos : (0 : ℝ) < 12 / (r * ε) :=
    div_pos (by norm_num) (mul_pos hr hε)
  have hprice_upper : (12 / (r * ε)) * Real.sqrt (2 * L'.cover) ≤
      Real.sqrt 2 * ((12 / ε) * Real.sqrt (2 * L.cover)) := by
    rw [hsqrt2cover, hsqrt2cover']
    have h1 : Real.sqrt 2 * Real.sqrt L'.cover ≤
        Real.sqrt 2 * (Real.sqrt 2 * r * Real.sqrt L.cover) :=
      mul_le_mul_of_nonneg_left hsqrt'_hi hsqrt2_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 hprice_coeff_pos.le
    have heq : 12 / (r * ε) *
          (Real.sqrt 2 * (Real.sqrt 2 * r * Real.sqrt L.cover)) =
        Real.sqrt 2 * (12 / ε * (Real.sqrt 2 * Real.sqrt L.cover)) := by
      field_simp <;> ring_nf <;>
        nlinarith only [Real.mul_self_sqrt
          (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith only [h2, heq]
  have hprice_lower : (1 / Real.sqrt 2) *
        ((12 / ε) * Real.sqrt (2 * L.cover)) ≤
      (12 / (r * ε)) * Real.sqrt (2 * L'.cover) := by
    rw [hsqrt2cover, hsqrt2cover']
    have h1 : Real.sqrt 2 * (r / Real.sqrt 2 * Real.sqrt L.cover) ≤
        Real.sqrt 2 * Real.sqrt L'.cover :=
      mul_le_mul_of_nonneg_left hsqrt'_lo hsqrt2_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 hprice_coeff_pos.le
    have heq : 1 / Real.sqrt 2 *
          (12 / ε * (Real.sqrt 2 * Real.sqrt L.cover)) =
        12 / (r * ε) *
          (Real.sqrt 2 * (r / Real.sqrt 2 * Real.sqrt L.cover)) := by
      field_simp <;> ring
    linarith only [h2, heq]
  exact ⟨L', hlegal, hd, hret, hslots, hfalse, hW, hQ, hD, hE,
    hcov_lo, hcov_hi, hratio, hK, hprice_lower, hprice_upper⟩
