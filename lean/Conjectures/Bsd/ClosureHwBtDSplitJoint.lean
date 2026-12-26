import Mathlib
import Conjectures.Bsd.ClosureHwBandCountBtJoint
import Conjectures.Bsd.ClosureHwEllBandwidthDiag
import Conjectures.Bsd.ClosureHwTaxlogTruncation
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- B_t jointly with D.  D splits at ell < t
versus ell at least t; the large ell weight
is at most sqrt (2 logp D_ge) / t, both ell
weighted weights are capped by 2 logp times
the matching D part, and with a smallest ell
eps the small part is capped through cost.
Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBtDSplitJointAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

lemma diag_ge (q : Strip) (d : Recipe) {t : ℝ}
    (ht : t ≤ q.ℓ) :
    t * Real.log 200 * (q.b * q.m) ^ 2 ≤ q.diag d := by
  have htax : Real.log 200 ≤ q.taxLog d :=
    (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  have hdiag : q.diag d =
      q.ℓ * ((q.b * q.m) ^ 2 * q.taxLog d) := by
    unfold Strip.diag
    ring
  rw [hdiag]
  have h1 : t * Real.log 200 ≤ q.ℓ * q.taxLog d :=
    mul_le_mul ht htax hlog_pos.le q.pos.le
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (q.b * q.m))
  have heq1 : t * Real.log 200 * (q.b * q.m) ^ 2 =
      (t * Real.log 200) * (q.b * q.m) ^ 2 := by ring
  have heq2 : q.ℓ * ((q.b * q.m) ^ 2 * q.taxLog d) =
      (q.ℓ * q.taxLog d) * (q.b * q.m) ^ 2 := by ring
  linarith only [h2, heq1, heq2]

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  have h := diag_ge q d (le_refl q.ℓ)
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  have hterm : (0 : ℝ) ≤ q.ℓ * Real.log 200 * (q.b * q.m) ^ 2 :=
    mul_nonneg (mul_nonneg q.pos.le hlog_pos.le) (sq_nonneg _)
  linarith only [h, hterm]

lemma cauchy_e {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (s : Finset (I × Bool)) :
    (∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤
      (∑ j ∈ s, (L.slot j).ℓ) *
        (∑ j ∈ s, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun j => Real.sqrt (L.slot j).ℓ)
    (fun j => Real.sqrt (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))
  have heq1 : (∑ j ∈ s, Real.sqrt (L.slot j).ℓ *
        (Real.sqrt (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))) =
      ∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (L.slot j).ℓ * Real.sqrt (L.slot j).ℓ =
        (L.slot j).ℓ :=
      Real.mul_self_sqrt (L.slot j).pos.le
    calc Real.sqrt (L.slot j).ℓ *
          (Real.sqrt (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))
        = (Real.sqrt (L.slot j).ℓ * Real.sqrt (L.slot j).ℓ) *
            ((L.slot j).b * (L.slot j).m) := by ring
      _ = (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
          rw [hsq]
          ring
  have heq2 : (∑ j ∈ s, (Real.sqrt (L.slot j).ℓ) ^ 2) =
      ∑ j ∈ s, (L.slot j).ℓ :=
    Finset.sum_congr rfl fun j _ =>
      Real.sq_sqrt (L.slot j).pos.le
  have heq3 : (∑ j ∈ s, (Real.sqrt (L.slot j).ℓ *
        ((L.slot j).b * (L.slot j).m)) ^ 2) =
      ∑ j ∈ s, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (L.slot j).pos.le]
  rw [heq1, heq2, heq3] at h
  exact h

end ClosureHwBtDSplitJointAux

open ClosureHwBtDSplitJointAux in
theorem Conjectures.Bsd.ClosureHwBtDSplitJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) + (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ t * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), ((L.slot j).b * (L.slot j).m) ^ 2) ∧ t * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (1 / 10) * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (1 / 10) * ((L.cost / (L.d.N : ℝ)) / (t * Real.log 200)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t) * ((∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / t) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) / (ε * Real.log 200) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ t * ((L.cost / (L.d.N : ℝ)) / (ε * Real.log 200)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover)) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover)) + Real.sqrt (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t) := by
  intro I E _ _ S L hL t ht
  set GE : Finset (I × Bool) :=
    Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ) with hGEdef
  set LT : Finset (I × Bool) :=
    Finset.univ.filter (fun j => (L.slot j).ℓ < t) with hLTdef
  obtain ⟨hcount, -, hBge_sq_count, hQge_cost, -, hsplitW,
    heps_band⟩ :=
    Conjectures.Bsd.ClosureHwBandCountBtJoint L hL t ht
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hell_sum : (∑ j, (L.slot j).ℓ) ≤ 2 * logp L.ret.p :=
    (Conjectures.Bsd.ClosureHwEllBandwidthDiag L hL).2.1
  have hsplitD : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) =
      (∑ j ∈ LT, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) +
        (∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (I × Bool))
      (fun j => (L.slot j).ℓ < t)
      (fun j => (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)
    have hnot : Finset.univ.filter
          (fun j => ¬ (L.slot j).ℓ < t) = GE := by
      refine Finset.filter_congr fun j _ => ?_
      simp only [not_lt]
    rw [hnot] at h
    linarith only [h]
  have hDlt_le : (∑ j ∈ LT, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      t * (∑ j ∈ LT, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjℓ : (L.slot j).ℓ < t := (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_right hjℓ.le (sq_nonneg _)
  have htQge_le : t * (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjℓ : t ≤ (L.slot j).ℓ := (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_right hjℓ (sq_nonneg _)
  have hDge_le_Q : (∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (1 / 10) * (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (L.slot j).short
      (sq_nonneg ((L.slot j).b * (L.slot j).m))
    linarith only [h]
  have hQge_le_D : (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / t := by
    rw [le_div_iff₀ ht]
    have heq : (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) * t =
        t * (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) := by ring
    linarith only [htQge_le, heq]
  have hDge_cost : (∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (1 / 10) * ((L.cost / (L.d.N : ℝ)) / (t * Real.log 200)) :=
    hDge_le_Q.trans (mul_le_mul_of_nonneg_left hQge_cost
      (by norm_num))
  have hcount_nonneg : (0 : ℝ) ≤ 2 * logp L.ret.p / t :=
    div_nonneg (by linarith only [hlogp]) ht.le
  have hBge_sq_D : (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      (2 * logp L.ret.p / t) *
        ((∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / t) :=
    hBge_sq_count.trans (mul_le_mul_of_nonneg_left hQge_le_D
      hcount_nonneg)
  have hBge_nonneg : (0 : ℝ) ≤
      ∑ j ∈ GE, (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ => bm_nonneg _
  have hDge_nonneg : (0 : ℝ) ≤
      ∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hBge_le_D : (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * logp L.ret.p *
        (∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t := by
    rw [le_div_iff₀ ht]
    apply Real.le_sqrt_of_sq_le
    have heq : ((∑ j ∈ GE, (L.slot j).b * (L.slot j).m) * t) ^ 2 =
        ((∑ j ∈ GE, (L.slot j).b * (L.slot j).m) ^ 2) * t ^ 2 := by ring
    rw [heq]
    have h := mul_le_mul_of_nonneg_right hBge_sq_D
      (sq_nonneg t)
    have heq2 : (2 * logp L.ret.p / t) *
          ((∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / t) *
          t ^ 2 =
        2 * logp L.ret.p *
          (∑ j ∈ GE, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
      have htne : t ≠ 0 := ht.ne'
      field_simp
    linarith only [h, heq2]
  have hE_bound : ∀ s : Finset (I × Bool),
      (∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤
        (2 * logp L.ret.p) *
          (∑ j ∈ s, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
    intro s
    have hs_ell : (∑ j ∈ s, (L.slot j).ℓ) ≤ 2 * logp L.ret.p :=
      (Finset.sum_le_univ_sum_of_nonneg
        (fun j => (L.slot j).pos.le)).trans hell_sum
    have hsD_nonneg : (0 : ℝ) ≤
        ∑ j ∈ s, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (L.slot j).pos.le (sq_nonneg _)
    exact (cauchy_e L s).trans
      (mul_le_mul_of_nonneg_right hs_ell hsD_nonneg)
  refine ⟨hsplitD, hDlt_le, htQge_le, hDge_le_Q, hQge_le_D,
    hDge_cost, hBge_sq_D, hBge_le_D, hE_bound LT, hE_bound GE,
    fun ε hε hge => ?_⟩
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
  have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) :=
    (Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL).1
  have hQlt_cost : (∑ j ∈ LT, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (L.cost / (L.d.N : ℝ)) / (ε * Real.log 200) := by
    rw [le_div_iff₀ (mul_pos hε hlog_pos)]
    calc (∑ j ∈ LT, ((L.slot j).b * (L.slot j).m) ^ 2) *
          (ε * Real.log 200)
        = ∑ j ∈ LT, ε * Real.log 200 *
            ((L.slot j).b * (L.slot j).m) ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ LT, (L.slot j).diag L.d := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact diag_ge (L.slot j) L.d (hℓ_all j)
      _ ≤ ∑ j, (L.slot j).diag L.d :=
          Finset.sum_le_univ_sum_of_nonneg fun j =>
            diag_nonneg (L.slot j) L.d
      _ ≤ L.cost / (L.d.N : ℝ) := hdiag_sum
  have hDlt_cost : (∑ j ∈ LT, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      t * ((L.cost / (L.d.N : ℝ)) / (ε * Real.log 200)) :=
    hDlt_le.trans (mul_le_mul_of_nonneg_left hQlt_cost ht.le)
  obtain ⟨hBt, -⟩ := heps_band ε hε hge
  refine ⟨hQlt_cost, hDlt_cost, hBt, ?_⟩
  rw [hsplitW]
  linarith only [hBt, hBge_le_D]
