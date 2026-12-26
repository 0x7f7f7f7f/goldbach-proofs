import Mathlib
import Conjectures.Bsd.ClosureHwRewardTranslateScale
import Conjectures.Bsd.ClosureHwDiagLogCostScale
import Conjectures.Bsd.ClosureHwTaxlogTruncation

/- Reward against diag on the scaling orbit.
One scaled layout has reward at most r Rb and
diag sum exactly r diag sum plus
r log (1 / r) D, so the reward ratio over
sqrt cover stays bounded while the diag ratio
grows with log (1 / r) D.  Reward cannot
absorb the diag log term; uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwRewardDiagJointScaleAux

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  have htax : Real.log 200 ≤ q.taxLog d :=
    (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  unfold Strip.diag
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _))
    (le_trans hlog_pos.le htax)

end ClosureHwRewardDiagJointScaleAux

open ClosureHwRewardDiagJointScaleAux in
theorem Conjectures.Bsd.ClosureHwRewardDiagJointScale :
    (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ L'.step = L.step ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧ (L'.slot j).ℓ = r * (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ |L'.reward R χ| ≤ r * (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ∧ (∑ j, (L'.slot j).diag L'.d) = r * (∑ j, (L.slot j).diag L.d) + r * Real.log (1 / r) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (r ^ 2 / 2) * L.cover ≤ L'.cover ∧ L'.cover ≤ (2 * r ^ 2) * L.cover ∧ (0 < L.cover → |L'.reward R χ| / Real.sqrt L'.cover ≤ Real.sqrt 2 * (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover) ∧ (0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) → 0 < L.cover → Real.log (1 / r) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt (2 * L.cover) ≤ (∑ j, (L'.slot j).diag L'.d) / Real.sqrt L'.cover)) ∧ ∀ M : ℝ, 0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) → 0 < L.cover → ∃ r' : ℝ, ∃ L'' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, 0 < r' ∧ r' ≤ 1 ∧ L''.Legal S ∧ M ≤ (∑ j, (L''.slot j).diag L''.d) / Real.sqrt L''.cover - |L''.reward R χ| / Real.sqrt L''.cover ∧ |L''.reward R χ| / Real.sqrt L''.cover ≤ Real.sqrt 2 * (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover) := by
  intro S θ
  obtain ⟨R, hgauss, hlayout⟩ :=
    Conjectures.Bsd.ClosureHwRewardTranslateScale S θ
  refine ⟨R, hgauss, fun {I E} _ _ L hL χ => ?_⟩
  have hRb_nonneg : (0 : ℝ) ≤
      ∑ a, weight (L.step a).q *
        min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ *
        (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m)) := by
    refine Finset.sum_nonneg fun a _ => ?_
    have hcoef : (0 : ℝ) ≤
        ((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m) := by
      have h1 : (0 : ℝ) ≤ (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b :=
        mul_nonneg (mul_nonneg (mul_nonneg
          (L.slot (L.step a).low).weight.le
          (le_trans zero_le_one (L.slot (L.step a).low).bank_one))
          (L.slot (L.step a).high).weight.le)
          (le_trans zero_le_one (L.slot (L.step a).high).bank_one)
      have h2 : (0 : ℝ) ≤ (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m) := by
        refine mul_nonneg ?_ (mul_nonneg
          (L.slot (L.step a).low).weight.le
          (L.slot (L.step a).high).weight.le)
        have h : (0 : ℝ) ≤ L.d.η ^ 2 / 3 :=
          div_nonneg (sq_nonneg _) (by norm_num)
        linarith only [h]
      linarith only [h1, h2]
    exact mul_nonneg (mul_nonneg (weight_pos (L.step a).q).le
      (le_min (L.slot (L.step a).low).pos.le
        (L.slot (L.step a).high).pos.le)) hcoef
  have hscale : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ L' : Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧
        L'.step = L.step ∧
        (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧
          (L'.slot j).ℓ = r * (L.slot j).ℓ ∧
          (L'.slot j).m = (L.slot j).m ∧
          (L'.slot j).C = (L.slot j).C ∧
          (L'.slot j).b = (L.slot j).b ∧
          (L'.slot j).σ = (L.slot j).σ) ∧
        |L'.reward R χ| ≤ r *
          (∑ a, weight (L.step a).q *
            min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ *
            (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
                (L.slot (L.step a).high).m *
                (L.slot (L.step a).high).b) +
              (2 + 2 * (L.d.η ^ 2 / 3)) *
                ((L.slot (L.step a).low).m *
                  (L.slot (L.step a).high).m))) ∧
        (∑ j, (L'.slot j).diag L'.d) =
          r * (∑ j, (L.slot j).diag L.d) +
            r * Real.log (1 / r) *
              (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧
        (r ^ 2 / 2) * L.cover ≤ L'.cover ∧
        L'.cover ≤ (2 * r ^ 2) * L.cover ∧
        (0 < L.cover → |L'.reward R χ| / Real.sqrt L'.cover ≤
          Real.sqrt 2 *
            (∑ a, weight (L.step a).q *
              min (L.slot (L.step a).low).ℓ
                (L.slot (L.step a).high).ℓ *
              (((L.slot (L.step a).low).m *
                  (L.slot (L.step a).low).b *
                  (L.slot (L.step a).high).m *
                  (L.slot (L.step a).high).b) +
                (2 + 2 * (L.d.η ^ 2 / 3)) *
                  ((L.slot (L.step a).low).m *
                    (L.slot (L.step a).high).m))) /
            Real.sqrt L.cover) ∧
        (0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) →
          0 < L.cover →
          Real.log (1 / r) *
              (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
              Real.sqrt (2 * L.cover) ≤
            (∑ j, (L'.slot j).diag L'.d) / Real.sqrt L'.cover) := by
    intro r hr hr1
    obtain ⟨L', hlegal, hd, hret, hstep, hslots, hbound,
      hcov_lo, hcov_hi⟩ := (hlayout L hL χ).2 r hr hr1
    obtain ⟨L'', -, hd'', -, hslots'', hdiag'', -, -, -, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwDiagLogCostScale L hL r hr hr1
    have hdiag_eq : (∑ j, (L'.slot j).diag L'.d) =
        ∑ j, (L''.slot j).diag L''.d := by
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨-, hℓ, hm, -, hb, -⟩ := hslots j
      obtain ⟨-, hℓ'', hm'', -, hb'', -⟩ := hslots'' j
      unfold Strip.diag Strip.taxLog
      rw [hd, hd'', hℓ, hℓ'', hm, hm'', hb, hb'']
    have hdiag : (∑ j, (L'.slot j).diag L'.d) =
        r * (∑ j, (L.slot j).diag L.d) +
          r * Real.log (1 / r) *
            (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
      rw [hdiag_eq]
      exact hdiag''
    refine ⟨L', hlegal, hd, hret, hstep, hslots, hbound, hdiag,
      hcov_lo, hcov_hi, fun hcover => ?_, fun hD hcover => ?_⟩
    · have hsqrt_pos : (0 : ℝ) < Real.sqrt L.cover :=
        Real.sqrt_pos.mpr hcover
      have hcover'_pos : (0 : ℝ) < L'.cover := by
        have h1 : (0 : ℝ) < (r ^ 2 / 2) * L.cover :=
          mul_pos (by positivity) hcover
        linarith only [h1, hcov_lo]
      have hsqrt'_pos : (0 : ℝ) < Real.sqrt L'.cover :=
        Real.sqrt_pos.mpr hcover'_pos
      have hsqrt'_ge : r / Real.sqrt 2 * Real.sqrt L.cover ≤
          Real.sqrt L'.cover := by
        have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 :=
          Real.sqrt_pos.mpr (by norm_num)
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
      set Rb : ℝ := ∑ a, weight (L.step a).q *
        min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ *
        (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m)) with hRbdef
      rw [div_le_iff₀ hsqrt'_pos]
      have h1 : |L'.reward R χ| ≤ r * Rb := hbound
      have h2 : (r * Rb) / (r / Real.sqrt 2 * Real.sqrt L.cover) =
          Real.sqrt 2 * Rb / Real.sqrt L.cover := by
        have hsqrt2_ne : Real.sqrt 2 ≠ 0 :=
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        have hrne : r ≠ 0 := hr.ne'
        have hsqrtne : Real.sqrt L.cover ≠ 0 := hsqrt_pos.ne'
        field_simp
      have h3 : r * Rb ≤
          (Real.sqrt 2 * Rb / Real.sqrt L.cover) * Real.sqrt L'.cover := by
        have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 :=
          Real.sqrt_pos.mpr (by norm_num)
        have hden_pos : (0 : ℝ) < r / Real.sqrt 2 * Real.sqrt L.cover :=
          mul_pos (div_pos hr hsqrt2_pos) hsqrt_pos
        have h4 : (r * Rb) / (r / Real.sqrt 2 * Real.sqrt L.cover) ≤
            (Real.sqrt 2 * Rb / Real.sqrt L.cover) := by
          rw [h2]
        have h5 := (div_le_iff₀ hden_pos).mp h4
        have h6 : (Real.sqrt 2 * Rb / Real.sqrt L.cover) *
              (r / Real.sqrt 2 * Real.sqrt L.cover) ≤
            (Real.sqrt 2 * Rb / Real.sqrt L.cover) *
              Real.sqrt L'.cover := by
          refine mul_le_mul_of_nonneg_left hsqrt'_ge ?_
          exact div_nonneg (mul_nonneg hsqrt2_pos.le hRb_nonneg)
            hsqrt_pos.le
        linarith only [h5, h6]
      linarith only [h1, h3]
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
  set Rb : ℝ := ∑ a, weight (L.step a).q *
    min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ *
    (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
      (2 + 2 * (L.d.η ^ 2 / 3)) *
        ((L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m)) with hRbdef
  set X : ℝ := (|M| + Real.sqrt 2 * Rb / Real.sqrt L.cover + 1) *
    Real.sqrt (2 * L.cover) / D with hXdef
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * L.cover) :=
    Real.sqrt_pos.mpr (by linarith only [hcover])
  have hsqrt_cover_pos : (0 : ℝ) < Real.sqrt L.cover :=
    Real.sqrt_pos.mpr hcover
  have hX_nonneg : (0 : ℝ) ≤ X := by
    rw [hXdef]
    refine div_nonneg (mul_nonneg ?_ hsqrt_pos.le) hD.le
    have h1 : (0 : ℝ) ≤ Real.sqrt 2 * Rb / Real.sqrt L.cover :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hRb_nonneg)
        hsqrt_cover_pos.le
    have h2 : (0 : ℝ) ≤ |M| := abs_nonneg M
    linarith only [h1, h2]
  set r' : ℝ := Real.exp (-X) with hr'def
  have hr'pos : 0 < r' := Real.exp_pos _
  have hr'1 : r' ≤ 1 := by
    rw [hr'def]
    have h : Real.exp (-X) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith only [hX_nonneg])
    rwa [Real.exp_zero] at h
  obtain ⟨L'', hlegal, -, -, -, -, -, -, -, -, hrew_ratio,
    hdiag_ratio⟩ := hscale r' hr'pos hr'1
  have hlog_r' : Real.log (1 / r') = X := by
    rw [hr'def, one_div, Real.log_inv, Real.log_exp]
    ring
  have hratio := hdiag_ratio hD hcover
  rw [hlog_r'] at hratio
  have hrew := hrew_ratio hcover
  have hXD : X * D / Real.sqrt (2 * L.cover) =
      |M| + Real.sqrt 2 * Rb / Real.sqrt L.cover + 1 := by
    rw [hXdef]
    have hDne : D ≠ 0 := hD.ne'
    have hsqrtne : Real.sqrt (2 * L.cover) ≠ 0 := hsqrt_pos.ne'
    field_simp
  have hM_le : M ≤ (∑ j, (L''.slot j).diag L''.d) /
        Real.sqrt L''.cover -
      |L''.reward R χ| / Real.sqrt L''.cover := by
    have h1 : M ≤ |M| := le_abs_self M
    linarith only [h1, hratio, hrew, hXD]
  exact ⟨r', L'', hr'pos, hr'1, hlegal, hM_le, hrew⟩
