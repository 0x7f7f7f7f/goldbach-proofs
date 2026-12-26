import Mathlib
import Conjectures.Bsd.ClosureHwEllScaleLegal
import Conjectures.Bsd.ClosureHwXTranslateLegal
import Conjectures.Bsd.ClosureHwTaxlogTruncation
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- Isolating the eps / sqrt cover ratio.  A
smallest-ell bound eps caps the total b m
weight and the taxLog weight, the termination
price bound is exactly a ratio bound, and a
ratio at least rho caps total weight by
sqrt 2 / rho.  Ell scaling moves the ratio by
at most sqrt 2 and x translation leaves it
exact, so its positive lower bound must be a
joint outside input; uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwEpsCoverRatioAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  have htax : Real.log 200 ≤ q.taxLog d :=
    (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  unfold Strip.diag
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _))
    (le_trans hlog_pos.le htax)

end ClosureHwEpsCoverRatioAux

open ClosureHwEpsCoverRatioAux in
theorem Conjectures.Bsd.ClosureHwEpsCoverRatio :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 * (L.slot j).taxLog L.d) ≤ L.cost / (L.d.N : ℝ) ∧ (∀ K : ℝ, 0 < K → ((12 / ε) * Real.sqrt (2 * L.cover) ≤ K ↔ 12 * Real.sqrt (2 * L.cover) / K ≤ ε)) ∧ (∀ ρ : ℝ, 0 < ρ → 0 < L.cover → ρ ≤ ε / Real.sqrt L.cover → (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt 2 / ρ) ∧ (∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ (∀ i : I, r * ε ≤ (L'.slot (i, false)).ℓ) ∧ (r ^ 2 / 2) * L.cover ≤ L'.cover ∧ L'.cover ≤ (2 * r ^ 2) * L.cover ∧ (0 < L.cover → (1 / Real.sqrt 2) * (ε / Real.sqrt L.cover) ≤ (r * ε) / Real.sqrt L'.cover ∧ (r * ε) / Real.sqrt L'.cover ≤ Real.sqrt 2 * (ε / Real.sqrt L.cover))) ∧ ∀ c : ℝ, ∃ L'' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L''.Legal S ∧ (∀ i : I, ε ≤ (L''.slot (i, false)).ℓ) ∧ L''.cover = L.cover ∧ ε / Real.sqrt L''.cover = ε / Real.sqrt L.cover) := by
  intro I E _ _ S L hL ε hε hge
  have hℓ_all : ∀ j : I × Bool, ε ≤ (L.slot j).ℓ := by
    intro j
    obtain ⟨i, b⟩ := j
    cases b with
    | false => exact hge i
    | true =>
      have hp := hL.pairs i
      rw [hp.ℓ]
      exact hge i
  have hellbm : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ≤ Real.sqrt (2 * L.cover) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.1
  have hW : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) := by
    calc ε * (∑ j, (L.slot j).b * (L.slot j).m)
        = ∑ j, ε * ((L.slot j).b * (L.slot j).m) :=
          by rw [Finset.mul_sum]
      _ ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
          refine Finset.sum_le_sum fun j _ => ?_
          have heq : (L.slot j).ℓ * (L.slot j).b *
                (L.slot j).m =
              (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) := by
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (hℓ_all j)
            (bm_nonneg _)
      _ ≤ Real.sqrt (2 * L.cover) := hellbm
  have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) :=
    (Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL).1
  have htaxW : ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 *
        (L.slot j).taxLog L.d) ≤ L.cost / (L.d.N : ℝ) := by
    calc ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d)
        = ∑ j, ε * (((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d) := by rw [Finset.mul_sum]
      _ ≤ ∑ j, (L.slot j).diag L.d := by
          refine Finset.sum_le_sum fun j _ => ?_
          have htax : Real.log 200 ≤ (L.slot j).taxLog L.d :=
            (Conjectures.Bsd.ClosureHwTaxlogTruncation.1
              (L.slot j) L.d).2.1
          have hlog_pos : (0 : ℝ) < Real.log 200 :=
            Real.log_pos (by norm_num)
          have hterm_nonneg : (0 : ℝ) ≤
              ((L.slot j).b * (L.slot j).m) ^ 2 *
                (L.slot j).taxLog L.d :=
            mul_nonneg (sq_nonneg _)
              (le_trans hlog_pos.le htax)
          have hdiag : (L.slot j).diag L.d =
              (L.slot j).ℓ * (((L.slot j).b * (L.slot j).m) ^ 2 *
                (L.slot j).taxLog L.d) := by
            unfold Strip.diag
            ring
          rw [hdiag]
          exact mul_le_mul_of_nonneg_right (hℓ_all j)
            hterm_nonneg
      _ ≤ L.cost / (L.d.N : ℝ) := hdiag_sum
  refine ⟨hW, htaxW, fun K hK => ?_, fun ρ hρ hcover hρle => ?_,
    fun r hr hr1 => ?_, fun c => ?_⟩
  · constructor
    · intro h
      rw [div_le_iff₀ hK]
      have h1 : (12 / ε) * Real.sqrt (2 * L.cover) ≤ K := h
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h1
      have heq : 12 * Real.sqrt (2 * L.cover) =
          12 * Real.sqrt (2 * L.cover) := rfl
      nlinarith only [h1, hK, hε]
    · intro h
      rw [div_le_iff₀ hK] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ hε]
      nlinarith only [h, hK, hε]
  · have hsqrt_pos : (0 : ℝ) < Real.sqrt L.cover :=
      Real.sqrt_pos.mpr hcover
    have hρ' : ρ * Real.sqrt L.cover ≤ ε :=
      (le_div_iff₀ hsqrt_pos).mp hρle
    have hsqrt2 : Real.sqrt (2 * L.cover) =
        Real.sqrt 2 * Real.sqrt L.cover := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hW_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).b * (L.slot j).m :=
      Finset.sum_nonneg fun j _ => bm_nonneg _
    have hρW : ρ * (∑ j, (L.slot j).b * (L.slot j).m) ≤
        Real.sqrt 2 := by
      have h1 : ρ * Real.sqrt L.cover *
            (∑ j, (L.slot j).b * (L.slot j).m) ≤
          ε * (∑ j, (L.slot j).b * (L.slot j).m) :=
        mul_le_mul_of_nonneg_right hρ' hW_nonneg
      have h2 : ρ * Real.sqrt L.cover *
            (∑ j, (L.slot j).b * (L.slot j).m) =
          Real.sqrt L.cover *
            (ρ * (∑ j, (L.slot j).b * (L.slot j).m)) := by ring
      have h3 : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
          Real.sqrt 2 * Real.sqrt L.cover := by
        rw [← hsqrt2]
        exact hW
      have h4 : Real.sqrt L.cover *
            (ρ * (∑ j, (L.slot j).b * (L.slot j).m)) ≤
          Real.sqrt L.cover * Real.sqrt 2 := by
        have heq : Real.sqrt 2 * Real.sqrt L.cover =
            Real.sqrt L.cover * Real.sqrt 2 := by ring
        linarith only [h1, h2, h3, heq]
      exact le_of_mul_le_mul_left h4 hsqrt_pos
    rw [le_div_iff₀ hρ]
    have heq : (∑ j, (L.slot j).b * (L.slot j).m) * ρ =
        ρ * (∑ j, (L.slot j).b * (L.slot j).m) := by ring
    linarith only [hρW, heq]
  · obtain ⟨L', hlegal, -, -, hslots, -, -, -, hcov_lo, hcov_hi,
      -, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwEllScaleLegal L hL r hr hr1
    refine ⟨L', hlegal, fun i => ?_, hcov_lo, hcov_hi,
      fun hcover => ?_⟩
    · have h1 : (L'.slot (i, false)).ℓ =
          r * (L.slot (i, false)).ℓ := (hslots (i, false)).2.1
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hge i) hr.le
    · have hsqrt_pos : (0 : ℝ) < Real.sqrt L.cover :=
        Real.sqrt_pos.mpr hcover
      have hcover'_pos : (0 : ℝ) < L'.cover := by
        have h1 : (0 : ℝ) < (r ^ 2 / 2) * L.cover :=
          mul_pos (by positivity) hcover
        linarith only [h1, hcov_lo]
      have hsqrt'_pos : (0 : ℝ) < Real.sqrt L'.cover :=
        Real.sqrt_pos.mpr hcover'_pos
      have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 :=
        Real.sqrt_pos.mpr (by norm_num)
      have hsqrt'_le : Real.sqrt L'.cover ≤
          r * Real.sqrt 2 * Real.sqrt L.cover := by
        have h1 : Real.sqrt L'.cover ≤
            Real.sqrt ((2 * r ^ 2) * L.cover) :=
          Real.sqrt_le_sqrt hcov_hi
        have h2 : Real.sqrt ((2 * r ^ 2) * L.cover) =
            r * Real.sqrt 2 * Real.sqrt L.cover := by
          have heq : (2 * r ^ 2) * L.cover =
              (r * Real.sqrt 2) ^ 2 * L.cover := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
            ring
          rw [heq, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (mul_nonneg hr.le hsqrt2_pos.le)]
        linarith only [h1, h2]
      have hsqrt'_ge : r / Real.sqrt 2 * Real.sqrt L.cover ≤
          Real.sqrt L'.cover := by
        have h1 : Real.sqrt ((r ^ 2 / 2) * L.cover) ≤
            Real.sqrt L'.cover := Real.sqrt_le_sqrt hcov_lo
        have h2 : Real.sqrt ((r ^ 2 / 2) * L.cover) =
            r / Real.sqrt 2 * Real.sqrt L.cover := by
          have heq : (r ^ 2 / 2) * L.cover =
              (r / Real.sqrt 2) ^ 2 * L.cover := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
          rw [heq, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (div_nonneg hr.le hsqrt2_pos.le)]
        linarith only [h1, h2]
      constructor
      · have h1 : (1 / Real.sqrt 2) * (ε / Real.sqrt L.cover) =
            ε / (Real.sqrt 2 * Real.sqrt L.cover) := by
          field_simp
        rw [h1, div_le_div_iff₀
          (mul_pos hsqrt2_pos hsqrt_pos) hsqrt'_pos]
        have h2 := mul_le_mul_of_nonneg_left hsqrt'_le hε.le
        have heq1 : ε * Real.sqrt L'.cover ≤
            ε * (r * Real.sqrt 2 * Real.sqrt L.cover) := h2
        have heq2 : ε * (r * Real.sqrt 2 * Real.sqrt L.cover) =
            (r * ε) * (Real.sqrt 2 * Real.sqrt L.cover) := by ring
        linarith only [heq1, heq2]
      · rw [div_le_iff₀ hsqrt'_pos]
        have h1 : Real.sqrt 2 * (ε / Real.sqrt L.cover) =
            (Real.sqrt 2 * ε) / Real.sqrt L.cover := by ring
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
        have h2 : (r / Real.sqrt 2 * Real.sqrt L.cover) *
              (Real.sqrt 2 * ε) ≤
            Real.sqrt L'.cover * (Real.sqrt 2 * ε) :=
          mul_le_mul_of_nonneg_right hsqrt'_ge
            (mul_nonneg hsqrt2_pos.le hε.le)
        have heq : (r / Real.sqrt 2 * Real.sqrt L.cover) *
              (Real.sqrt 2 * ε) =
            (r * ε) * Real.sqrt L.cover := by
          field_simp
        linarith only [h2, heq]
  · obtain ⟨L'', hlegal, -, -, hslots, -, -, hcover_eq, -, -,
      -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwXTranslateLegal L hL c
    refine ⟨L'', hlegal, fun i => ?_, hcover_eq, ?_⟩
    · have h1 : (L''.slot (i, false)).ℓ =
          (L.slot (i, false)).ℓ := (hslots (i, false)).2.1
      rw [h1]
      exact hge i
    · rw [hcover_eq]
