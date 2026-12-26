import Mathlib
import Conjectures.Bsd.ClosureHwEpsCoverRatio
import Conjectures.Bsd.ClosureHwTaxlogTruncation
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- Cross bounds between eps / sqrt cover and
D.  A smallest ell eps gives eps Q at most D
at most Q / 10, eps D at most cost over
10 log 200, and eps times weight squared at
most the slot count times D; a ratio bound
rho or a termination price K then caps Q
through D.  The ratio lower bound itself is
not proved; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwEpsDCrossAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

lemma diag_ge_d (q : Strip) (d : Recipe) :
    Real.log 200 * (q.ℓ * (q.b * q.m) ^ 2) ≤ q.diag d := by
  have htax : Real.log 200 ≤ q.taxLog d :=
    (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have hdiag : q.diag d =
      q.ℓ * ((q.b * q.m) ^ 2 * q.taxLog d) := by
    unfold Strip.diag
    ring
  rw [hdiag]
  have hterm : (0 : ℝ) ≤ q.ℓ * (q.b * q.m) ^ 2 :=
    mul_nonneg q.pos.le (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left htax hterm
  have heq1 : q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d =
      q.ℓ * ((q.b * q.m) ^ 2 * q.taxLog d) := by ring
  linarith only [h, heq1]

end ClosureHwEpsDCrossAux

open ClosureHwEpsDCrossAux in
theorem Conjectures.Bsd.ClosureHwEpsDCross :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (1 / 10) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ ε * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) / (10 * Real.log 200) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∀ ρ : ℝ, 0 < ρ → 0 < L.cover → ρ ≤ ε / Real.sqrt L.cover → (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt 2 / ρ ∧ ρ * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ε * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / ε) ∧ ∀ K : ℝ, 0 < K → 0 < L.cover → (12 / ε) * Real.sqrt (2 * L.cover) ≤ K → (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) * K / (12 * Real.sqrt (2 * L.cover))) := by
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
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  obtain ⟨hεW, -, hKiff, hρW, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEpsCoverRatio L hL ε hε hge
  have hεQ_D : ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hℓ_all j) (sq_nonneg _)
  have hD_Q : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (1 / 10) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (L.slot j).short
      (sq_nonneg ((L.slot j).b * (L.slot j).m))
    linarith only [h]
  have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) :=
    (Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL).1
  have hlogD : Real.log 200 *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      L.cost / (L.d.N : ℝ) := by
    have h1 : Real.log 200 *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        ∑ j, (L.slot j).diag L.d := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => diag_ge_d (L.slot j) L.d
    linarith only [h1, hdiag_sum]
  have hεD : ε *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (L.cost / (L.d.N : ℝ)) / (10 * Real.log 200) := by
    have h1 : ε *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        (1 / 10) * (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hD_Q hε.le
      have heq : ε * ((1 / 10) *
            (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) =
          (1 / 10) * (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) := by
        ring
      linarith only [h, heq]
    have h2 : (1 / 10) * (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) ≤
        (1 / 10) * ((L.cost / (L.d.N : ℝ)) / Real.log 200) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [le_div_iff₀ hlog_pos]
      have heq : (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) *
            Real.log 200 =
          Real.log 200 *
            (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hεQ_D hlog_pos.le
      linarith only [h3, hlogD, heq]
    have heq : (1 / 10) * ((L.cost / (L.d.N : ℝ)) / Real.log 200) =
        (L.cost / (L.d.N : ℝ)) / (10 * Real.log 200) := by
      have hlogne : Real.log 200 ≠ 0 := hlog_pos.ne'
      field_simp
    linarith only [h1, h2, heq]
  have hW_Q : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ => (1 : ℝ))
      (fun j => (L.slot j).b * (L.slot j).m)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h
    exact h
  have hcard_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
    exact_mod_cast Nat.zero_le _
  have hεW_D : ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hW_Q hε.le
    have h2 := mul_le_mul_of_nonneg_left hεQ_D hcard_nonneg
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) := by ring
    linarith only [h1, h2, heq1]
  have hD_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hQ_Dε : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / ε := by
    rw [le_div_iff₀ hε]
    have heq : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) * ε =
        ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by ring
    linarith only [hεQ_D, heq]
  refine ⟨hεQ_D, hD_Q, hlogD, hεD, hεW, hW_Q, hεW_D,
    fun ρ hρ hcover hρle => ⟨hρW ρ hρ hcover hρle, ?_, hQ_Dε⟩,
    fun K hK hcover hprice => ?_⟩
  · have h := mul_le_mul_of_nonneg_right hρle hD_nonneg
    have heq : (ε / Real.sqrt L.cover) *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) =
        ε * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
          Real.sqrt L.cover := by ring
    linarith only [h, heq]
  · have hε_ge : 12 * Real.sqrt (2 * L.cover) / K ≤ ε :=
      (hKiff K hK).mp hprice
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * L.cover) :=
      Real.sqrt_pos.mpr (by linarith only [hcover])
    rw [le_div_iff₀ (mul_pos (by norm_num) hsqrt_pos)]
    have h1 : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) *
          (12 * Real.sqrt (2 * L.cover)) ≤
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) * K := by
      have hQ_nonneg : (0 : ℝ) ≤
          ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have h2 : (12 * Real.sqrt (2 * L.cover)) *
            (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
          (K * ε) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
        have h3 : 12 * Real.sqrt (2 * L.cover) ≤ K * ε := by
          rw [div_le_iff₀ hK] at hε_ge
          linarith only [hε_ge]
        exact mul_le_mul_of_nonneg_right h3 hQ_nonneg
      have h4 := mul_le_mul_of_nonneg_left hεQ_D hK.le
      have heq1 : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) *
            (12 * Real.sqrt (2 * L.cover)) =
          (12 * Real.sqrt (2 * L.cover)) *
            (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by ring
      have heq2 : (K * ε) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) =
          K * (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) := by ring
      have heq3 : K * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) =
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) * K := by
        ring
      linarith only [h2, h4, heq1, heq2, heq3]
    exact h1
