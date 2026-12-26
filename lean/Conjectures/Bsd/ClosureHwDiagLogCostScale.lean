import Mathlib
import Conjectures.Bsd.ClosureHwEllScaleLegal
import Conjectures.Bsd.ClosureHwTaxlogTruncation
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- The diag log (1 / r) term jointly with cost
scaling.  Scaling every ell by r gives diag sum
exactly r diag sum + r log (1 / r) D with
D = sum ell (b m) ^ 2, lin sum exactly r lin
sum, and cost exactly N times the diag part
plus r lin sum plus slots times fee.  Hence
diag sum / sqrt cover is at least
log (1 / r) D / sqrt (2 cover), unbounded as
r shrinks when D and cover are positive: ell
scaling is not a symmetry of diag or cost, D
is a separate joint input, and uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDiagLogCostScaleAux

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  have htax : Real.log 200 ≤ q.taxLog d :=
    (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  unfold Strip.diag
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _))
    (le_trans hlog_pos.le htax)

lemma lin_scale {I E : Type} [Fintype I] [Fintype E]
    {L L' : Layout I E} {r : ℝ}
    (hd : L'.d = L.d)
    (hslots : ∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧
      (L'.slot j).ℓ = r * (L.slot j).ℓ ∧
      (L'.slot j).m = (L.slot j).m ∧
      (L'.slot j).C = (L.slot j).C ∧
      (L'.slot j).b = (L.slot j).b ∧
      (L'.slot j).σ = (L.slot j).σ) :
    (∑ j, (L'.slot j).lin L'.d) =
      r * (∑ j, (L.slot j).lin L.d) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨-, hℓ, hm, hC, hb, -⟩ := hslots j
  unfold Strip.lin Strip.tail
  rw [hd, hℓ, hm, hb, hC]
  ring

lemma cost_exact {I E : Type} [Fintype I] [Fintype E]
    {L L' : Layout I E} {r : ℝ}
    (hd : L'.d = L.d)
    (hslots : ∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧
      (L'.slot j).ℓ = r * (L.slot j).ℓ ∧
      (L'.slot j).m = (L.slot j).m ∧
      (L'.slot j).C = (L.slot j).C ∧
      (L'.slot j).b = (L.slot j).b ∧
      (L'.slot j).σ = (L.slot j).σ)
    (hdiag : (∑ j, (L'.slot j).diag L'.d) =
      r * (∑ j, (L.slot j).diag L.d) +
        r * Real.log (1 / r) *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b *
            (L.slot j).m) ^ 2)) :
    L'.cost = (L.d.N : ℝ) *
        (r * (∑ j, (L.slot j).diag L.d) +
          r * Real.log (1 / r) *
            (∑ j, (L.slot j).ℓ * ((L.slot j).b *
              (L.slot j).m) ^ 2)) +
      r * (∑ j, (L.slot j).lin L.d) +
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee := by
  have hlin := lin_scale hd hslots
  have hcost : L'.cost = ∑ j, (L'.slot j).cost L'.d := rfl
  rw [hcost]
  have hterm : ∀ j : I × Bool, (L'.slot j).cost L'.d =
      (L.d.N : ℝ) * (L'.slot j).diag L'.d +
        (L'.slot j).lin L'.d + L.d.fee := by
    intro j
    unfold Strip.cost
    rw [hd]
  rw [Finset.sum_congr rfl fun j _ => hterm j,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hdiag, hlin, Finset.sum_const,
    nsmul_eq_mul]

lemma ratio_ge {I E : Type} [Fintype I] [Fintype E]
    {L L' : Layout I E} {r : ℝ} (hr : 0 < r)
    (hdiag : (∑ j, (L'.slot j).diag L'.d) =
      r * (∑ j, (L.slot j).diag L.d) +
        r * Real.log (1 / r) *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b *
            (L.slot j).m) ^ 2))
    (hcov_lo : (r ^ 2 / 2) * L.cover ≤ L'.cover)
    (hcov_hi : L'.cover ≤ (2 * r ^ 2) * L.cover)
    (hD : 0 < ∑ j, (L.slot j).ℓ * ((L.slot j).b *
      (L.slot j).m) ^ 2)
    (hcover : 0 < L.cover) :
    Real.log (1 / r) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b *
          (L.slot j).m) ^ 2) / Real.sqrt (2 * L.cover) ≤
      (∑ j, (L'.slot j).diag L'.d) / Real.sqrt L'.cover := by
  set D : ℝ := ∑ j, (L.slot j).ℓ * ((L.slot j).b *
    (L.slot j).m) ^ 2 with hDdef
  have hdiag_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).diag L.d :=
    Finset.sum_nonneg fun j _ => diag_nonneg _ _
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (1 / r) ∨
      Real.log (1 / r) * D ≤ 0 := by
    by_cases h : (0 : ℝ) ≤ Real.log (1 / r)
    · exact Or.inl h
    · exact Or.inr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge h) hD.le)
  have hdiag'_ge : r * (Real.log (1 / r) * D) ≤
      ∑ j, (L'.slot j).diag L'.d := by
    rw [hdiag]
    have heq : r * Real.log (1 / r) * D =
        r * (Real.log (1 / r) * D) := by ring
    have hterm : (0 : ℝ) ≤ r * (∑ j, (L.slot j).diag L.d) :=
      mul_nonneg hr.le hdiag_nonneg
    linarith only [heq, hterm]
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
  rw [div_le_div_iff₀ hsqrt_pos hsqrt'_pos]
  rcases hlog_nonneg with hlog | hlogD
  · have h1 : (Real.log (1 / r) * D) * Real.sqrt L'.cover ≤
        (Real.log (1 / r) * D) *
          (r * Real.sqrt (2 * L.cover)) :=
      mul_le_mul_of_nonneg_left hsqrt'_le
        (mul_nonneg hlog hD.le)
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
  · have hdiag'_nonneg : (0 : ℝ) ≤
        ∑ j, (L'.slot j).diag L'.d :=
      Finset.sum_nonneg fun j _ => diag_nonneg _ _
    have h1 : (Real.log (1 / r) * D) * Real.sqrt L'.cover ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlogD hsqrt'_pos.le
    have h2 : (0 : ℝ) ≤ (∑ j, (L'.slot j).diag L'.d) *
        Real.sqrt (2 * L.cover) :=
      mul_nonneg hdiag'_nonneg hsqrt_pos.le
    linarith only [h1, h2]

end ClosureHwDiagLogCostScaleAux

open ClosureHwDiagLogCostScaleAux in
theorem Conjectures.Bsd.ClosureHwDiagLogCostScale :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧ (L'.slot j).ℓ = r * (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ (∑ j, (L'.slot j).diag L'.d) = r * (∑ j, (L.slot j).diag L.d) + r * Real.log (1 / r) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L'.slot j).lin L'.d) = r * (∑ j, (L.slot j).lin L.d) ∧ L'.cost = (L.d.N : ℝ) * (r * (∑ j, (L.slot j).diag L.d) + r * Real.log (1 / r) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) + r * (∑ j, (L.slot j).lin L.d) + ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ∧ (r ^ 2 / 2) * L.cover ≤ L'.cover ∧ L'.cover ≤ (2 * r ^ 2) * L.cover ∧ (0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) → 0 < L.cover → Real.log (1 / r) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt (2 * L.cover) ≤ (∑ j, (L'.slot j).diag L'.d) / Real.sqrt L'.cover) ∧ ∀ M : ℝ, 0 < (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) → 0 < L.cover → ∃ r' : ℝ, ∃ L'' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, 0 < r' ∧ r' ≤ 1 ∧ L''.Legal S ∧ M ≤ (∑ j, (L''.slot j).diag L''.d) / Real.sqrt L''.cover ∧ M ≤ (L''.cost / (L.d.N : ℝ)) / Real.sqrt L''.cover) := by
  intro I E _ _ S L hL r hr hr1
  obtain ⟨L', hlegal, hd, hret, hslots, -, -, -, hcov_lo,
    hcov_hi, -, hdiag_slot, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllScaleLegal L hL r hr hr1
  have hdiag : (∑ j, (L'.slot j).diag L'.d) =
      r * (∑ j, (L.slot j).diag L.d) +
        r * Real.log (1 / r) *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b *
            (L.slot j).m) ^ 2) := by
    rw [Finset.sum_congr rfl fun j _ => hdiag_slot j,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨L', hlegal, hd, hret, hslots, hdiag,
    lin_scale hd hslots, cost_exact hd hslots hdiag,
    hcov_lo, hcov_hi, fun hD hcover =>
      ratio_ge hr hdiag hcov_lo hcov_hi hD hcover,
    fun M hD hcover => ?_⟩
  set D : ℝ := ∑ j, (L.slot j).ℓ * ((L.slot j).b *
    (L.slot j).m) ^ 2 with hDdef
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
  obtain ⟨L'', hlegal'', hd'', -, -, -, -, -, hcov_lo'',
    hcov_hi'', -, hdiag_slot'', -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllScaleLegal L hL r' hr'pos hr'1
  have hdiag'' : (∑ j, (L''.slot j).diag L''.d) =
      r' * (∑ j, (L.slot j).diag L.d) +
        r' * Real.log (1 / r') * D := by
    rw [Finset.sum_congr rfl fun j _ => hdiag_slot'' j,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlog_r' : Real.log (1 / r') = X := by
    rw [hr'def, one_div, Real.log_inv, Real.log_exp]
    ring
  have hratio := ratio_ge hr'pos hdiag'' hcov_lo'' hcov_hi'' hD hcover
  rw [hlog_r'] at hratio
  have hM_le : M ≤ X * D / Real.sqrt (2 * L.cover) := by
    rw [hXdef]
    have heq : (|M| * Real.sqrt (2 * L.cover) / D + 1) * D /
          Real.sqrt (2 * L.cover) =
        |M| + D / Real.sqrt (2 * L.cover) := by
      field_simp
    rw [heq]
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : (0 : ℝ) ≤ D / Real.sqrt (2 * L.cover) :=
      div_nonneg hD.le hsqrt_pos.le
    linarith only [h1, h2]
  have hdiag_ratio : M ≤
      (∑ j, (L''.slot j).diag L''.d) / Real.sqrt L''.cover :=
    hM_le.trans hratio
  have hcover''_pos : (0 : ℝ) < L''.cover := by
    have h1 : (0 : ℝ) < (r' ^ 2 / 2) * L.cover :=
      mul_pos (by positivity) hcover
    linarith only [h1, hcov_lo'']
  have hsqrt''_pos : (0 : ℝ) < Real.sqrt L''.cover :=
    Real.sqrt_pos.mpr hcover''_pos
  have hdiag_le_cost :
      (∑ j, (L''.slot j).diag L''.d) ≤
        L''.cost / (L.d.N : ℝ) := by
    have h := (Conjectures.Bsd.ClosureHwPairDiagCostReward.1
      L'' hlegal'').1
    have hN : (L''.d.N : ℝ) = (L.d.N : ℝ) := by rw [hd'']
    rwa [hN] at h
  have hcost_ratio : M ≤
      (L''.cost / (L.d.N : ℝ)) / Real.sqrt L''.cover := by
    refine hdiag_ratio.trans ?_
    exact div_le_div_of_nonneg_right hdiag_le_cost
      hsqrt''_pos.le
  exact ⟨r', L'', hr'pos, hr'1, hlegal'', hdiag_ratio,
    hcost_ratio⟩
