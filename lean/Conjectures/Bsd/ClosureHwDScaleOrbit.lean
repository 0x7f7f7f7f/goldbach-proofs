import Mathlib
import Conjectures.Bsd.ClosureHwDiagLogCostScale
import Conjectures.Bsd.ClosureHwTaxlogTruncation

/- D on the scaling orbit.  Scaling ell by r
multiplies D and the ell weighted weight by r,
leaves total weight and Q exact, and moves
D / sqrt cover by at most sqrt 2, while the
diag ratio gains log (1 / r) D / sqrt (2 cover)
and is unbounded.  The blow up is the log
factor alone; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDScaleOrbitAux

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  have htax : Real.log 200 ≤ q.taxLog d :=
    (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  unfold Strip.diag
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _))
    (le_trans hlog_pos.le htax)

end ClosureHwDScaleOrbitAux

open ClosureHwDScaleOrbitAux in
theorem Conjectures.Bsd.ClosureHwDScaleOrbit :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧ (L'.slot j).ℓ = r * (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) = r * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L'.slot j).b * (L'.slot j).m) = (∑ j, (L.slot j).b * (L.slot j).m) ∧ (∑ j, ((L'.slot j).b * (L'.slot j).m) ^ 2) = (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L'.slot j).ℓ * (L'.slot j).b * (L'.slot j).m) = r * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧ (∑ j, (L'.slot j).diag L'.d) = r * (∑ j, (L.slot j).diag L.d) + r * Real.log (1 / r) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (r ^ 2 / 2) * L.cover ≤ L'.cover ∧ L'.cover ≤ (2 * r ^ 2) * L.cover ∧ (0 < L.cover → (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) / Real.sqrt L'.cover ≤ Real.sqrt 2 * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover) ∧ (1 / Real.sqrt 2) * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover) ≤ (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) / Real.sqrt L'.cover) ∧ (0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) → 0 < L.cover → Real.log (1 / r) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt (2 * L.cover) ≤ (∑ j, (L'.slot j).diag L'.d) / Real.sqrt L'.cover)) ∧ ∀ M : ℝ, 0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) → 0 < L.cover → ∃ r' : ℝ, ∃ L'' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, 0 < r' ∧ r' ≤ 1 ∧ L''.Legal S ∧ M ≤ (∑ j, (L''.slot j).diag L''.d) / Real.sqrt L''.cover ∧ (∑ j, (L''.slot j).ℓ * ((L''.slot j).b * (L''.slot j).m) ^ 2) / Real.sqrt L''.cover ≤ Real.sqrt 2 * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover) ∧ (∑ j, (L''.slot j).b * (L''.slot j).m) = (∑ j, (L.slot j).b * (L.slot j).m)) := by
  intro I E _ _ S L hL
  have hscale : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ L' : Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧
        (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧
          (L'.slot j).ℓ = r * (L.slot j).ℓ ∧
          (L'.slot j).m = (L.slot j).m ∧
          (L'.slot j).C = (L.slot j).C ∧
          (L'.slot j).b = (L.slot j).b ∧
          (L'.slot j).σ = (L.slot j).σ) ∧
        (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) =
          r * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧
        (∑ j, (L'.slot j).b * (L'.slot j).m) =
          ∑ j, (L.slot j).b * (L.slot j).m ∧
        (∑ j, ((L'.slot j).b * (L'.slot j).m) ^ 2) =
          ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 ∧
        (∑ j, (L'.slot j).ℓ * (L'.slot j).b * (L'.slot j).m) =
          r * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧
        (∑ j, (L'.slot j).diag L'.d) =
          r * (∑ j, (L.slot j).diag L.d) +
            r * Real.log (1 / r) *
              (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧
        (r ^ 2 / 2) * L.cover ≤ L'.cover ∧
        L'.cover ≤ (2 * r ^ 2) * L.cover ∧
        (0 < L.cover →
          (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) /
              Real.sqrt L'.cover ≤
            Real.sqrt 2 *
              ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
                Real.sqrt L.cover) ∧
          (1 / Real.sqrt 2) *
              ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
                Real.sqrt L.cover) ≤
            (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) /
              Real.sqrt L'.cover) ∧
        (0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) →
          0 < L.cover →
          Real.log (1 / r) *
              (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
              Real.sqrt (2 * L.cover) ≤
            (∑ j, (L'.slot j).diag L'.d) / Real.sqrt L'.cover) := by
    intro r hr hr1
    obtain ⟨L', hlegal, hd, hret, hslots, hdiag, -, -, hcov_lo,
      hcov_hi, -, -⟩ :=
      Conjectures.Bsd.ClosureHwDiagLogCostScale L hL r hr hr1
    have hD' : (∑ j, (L'.slot j).ℓ * ((L'.slot j).b * (L'.slot j).m) ^ 2) =
        r * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨-, hℓ, hm, -, hb, -⟩ := hslots j
      rw [hℓ, hm, hb]
      ring
    have hW' : (∑ j, (L'.slot j).b * (L'.slot j).m) =
        ∑ j, (L.slot j).b * (L.slot j).m := by
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨-, -, hm, -, hb, -⟩ := hslots j
      rw [hm, hb]
    have hQ' : (∑ j, ((L'.slot j).b * (L'.slot j).m) ^ 2) =
        ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨-, -, hm, -, hb, -⟩ := hslots j
      rw [hm, hb]
    have hE' : (∑ j, (L'.slot j).ℓ * (L'.slot j).b * (L'.slot j).m) =
        r * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨-, hℓ, hm, -, hb, -⟩ := hslots j
      rw [hℓ, hm, hb]
      ring
    have hD_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (L.slot j).pos.le (sq_nonneg _)
    refine ⟨L', hlegal, hd, hret, hslots, hD', hW', hQ', hE',
      hdiag, hcov_lo, hcov_hi, fun hcover => ?_,
      fun hD hcover => ?_⟩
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
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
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
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          rw [heq, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (div_nonneg hr.le hsqrt2_pos.le)]
        linarith only [h1, h2]
      set D : ℝ :=
        ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 with hDdef
      constructor
      · rw [hD', div_le_iff₀ hsqrt'_pos]
        have h1 : Real.sqrt 2 * (D / Real.sqrt L.cover) =
            (Real.sqrt 2 * D) / Real.sqrt L.cover := by ring
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
        have h2 : (r / Real.sqrt 2 * Real.sqrt L.cover) *
              (Real.sqrt 2 * D) ≤
            Real.sqrt L'.cover * (Real.sqrt 2 * D) :=
          mul_le_mul_of_nonneg_right hsqrt'_ge
            (mul_nonneg hsqrt2_pos.le hD_nonneg)
        have heq : (r / Real.sqrt 2 * Real.sqrt L.cover) *
              (Real.sqrt 2 * D) =
            (r * D) * Real.sqrt L.cover := by
          have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
          field_simp
        linarith only [h2, heq]
      · rw [hD']
        have h1 : (1 / Real.sqrt 2) * (D / Real.sqrt L.cover) =
            D / (Real.sqrt 2 * Real.sqrt L.cover) := by
          field_simp
        rw [h1, div_le_div_iff₀
          (mul_pos hsqrt2_pos hsqrt_pos) hsqrt'_pos]
        have h2 := mul_le_mul_of_nonneg_left hsqrt'_le hD_nonneg
        have heq : D * (r * Real.sqrt 2 * Real.sqrt L.cover) =
            (r * D) * (Real.sqrt 2 * Real.sqrt L.cover) := by ring
        linarith only [h2, heq]
    · have hlog_nonneg : (0 : ℝ) ≤ Real.log (1 / r) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hr]
        linarith only [hr1]
      have hdiag_nonneg : (0 : ℝ) ≤
          ∑ j, (L.slot j).diag L.d :=
        Finset.sum_nonneg fun j _ => diag_nonneg _ _
      have hcover'_pos : (0 : ℝ) < L'.cover := by
        have h1 : (0 : ℝ) < (r ^ 2 / 2) * L.cover :=
          mul_pos (by positivity) hcover
        linarith only [h1, hcov_lo]
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * L.cover) :=
        Real.sqrt_pos.mpr (by linarith only [hcover])
      have hsqrt'_pos : (0 : ℝ) < Real.sqrt L'.cover :=
        Real.sqrt_pos.mpr hcover'_pos
      have hsqrt'_le : Real.sqrt L'.cover ≤
          r * Real.sqrt (2 * L.cover) := by
        have h1 : Real.sqrt L'.cover ≤
            Real.sqrt ((2 * r ^ 2) * L.cover) :=
          Real.sqrt_le_sqrt hcov_hi
        have h2 : Real.sqrt ((2 * r ^ 2) * L.cover) =
            r * Real.sqrt (2 * L.cover) := by
          have heq : (2 * r ^ 2) * L.cover =
              r ^ 2 * (2 * L.cover) := by ring
          rw [heq, Real.sqrt_mul (sq_nonneg r),
            Real.sqrt_sq hr.le]
        linarith only [h1, h2]
      set D : ℝ :=
        ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 with hDdef
      have hdiag'_ge : r * (Real.log (1 / r) * D) ≤
          ∑ j, (L'.slot j).diag L'.d := by
        rw [hdiag]
        have heq : r * Real.log (1 / r) * D =
            r * (Real.log (1 / r) * D) := by ring
        have hterm : (0 : ℝ) ≤ r * (∑ j, (L.slot j).diag L.d) :=
          mul_nonneg hr.le hdiag_nonneg
        linarith only [heq, hterm]
      rw [div_le_div_iff₀ hsqrt_pos hsqrt'_pos]
      have h1 : (Real.log (1 / r) * D) * Real.sqrt L'.cover ≤
          (Real.log (1 / r) * D) *
            (r * Real.sqrt (2 * L.cover)) :=
        mul_le_mul_of_nonneg_left hsqrt'_le
          (mul_nonneg hlog_nonneg hD.le)
      have h2 : (r * (Real.log (1 / r) * D)) *
            Real.sqrt (2 * L.cover) ≤
          (∑ j, (L'.slot j).diag L'.d) *
            Real.sqrt (2 * L.cover) :=
        mul_le_mul_of_nonneg_right hdiag'_ge hsqrt_pos.le
      have heq1 : (Real.log (1 / r) * D) *
            (r * Real.sqrt (2 * L.cover)) =
          (r * (Real.log (1 / r) * D)) *
            Real.sqrt (2 * L.cover) := by ring
      linarith only [h1, h2, heq1]
  refine ⟨hscale, fun M hD hcover => ?_⟩
  set D : ℝ :=
    ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 with hDdef
  set X : ℝ := |M| * Real.sqrt (2 * L.cover) / D + 1 with hXdef
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * L.cover) :=
    Real.sqrt_pos.mpr (by linarith only [hcover])
  have hX_nonneg : (0 : ℝ) ≤ X := by
    rw [hXdef]
    have h1 : (0 : ℝ) ≤ |M| * Real.sqrt (2 * L.cover) / D :=
      div_nonneg (mul_nonneg (abs_nonneg M) hsqrt_pos.le) hD.le
    linarith only [h1]
  set r' : ℝ := Real.exp (-X) with hr'def
  have hr'pos : 0 < r' := Real.exp_pos _
  have hr'1 : r' ≤ 1 := by
    rw [hr'def]
    have h : Real.exp (-X) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith only [hX_nonneg])
    rwa [Real.exp_zero] at h
  obtain ⟨L'', hlegal, -, -, -, -, hW'', -, -, -, -, -,
    hDratio, hdiagratio⟩ := hscale r' hr'pos hr'1
  have hlog_r' : Real.log (1 / r') = X := by
    rw [hr'def, one_div, Real.log_inv, Real.log_exp]
    ring
  have hratio := hdiagratio hD hcover
  rw [hlog_r'] at hratio
  have hM_le : M ≤ X * D / Real.sqrt (2 * L.cover) := by
    rw [hXdef]
    have heq : (|M| * Real.sqrt (2 * L.cover) / D + 1) * D /
          Real.sqrt (2 * L.cover) =
        |M| + D / Real.sqrt (2 * L.cover) := by
      have hDne : D ≠ 0 := hD.ne'
      have hsqrtne : Real.sqrt (2 * L.cover) ≠ 0 := hsqrt_pos.ne'
      field_simp
    rw [heq]
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : (0 : ℝ) ≤ D / Real.sqrt (2 * L.cover) :=
      div_nonneg hD.le hsqrt_pos.le
    linarith only [h1, h2]
  exact ⟨r', L'', hr'pos, hr'1, hlegal, hM_le.trans hratio,
    (hDratio hcover).1, hW''⟩
