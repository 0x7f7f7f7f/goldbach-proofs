import Mathlib
import Conjectures.Bsd.ClosureHwEllBandwidthDiag
import Conjectures.Bsd.ClosureHwTaxlogTruncation
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwTerminateLayersMinell
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- Band count jointly with B_t.  At most
2 logp / t slots have ell at least t, their
b m weight is at most sqrt (2 cover) / t, and
Cauchy with the count plus diag =
ell (b m) ^ 2 taxLog, taxLog at least log 200,
bounds its square by (2 logp / t) times
(cost / N) / (t log 200).  Total weight splits
as B_t plus the large-ell part; the small-ell
part still needs a smallest-ell input eps, and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBandCountBtJointAux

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

end ClosureHwBandCountBtJointAux

open ClosureHwBandCountBtJointAux in
theorem Conjectures.Bsd.ClosureHwBandCountBtJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → ((Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)).card : ℝ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t) * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) / (t * Real.log 200) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t) * ((L.cost / (L.d.N : ℝ)) / (t * Real.log 200)) ∧ (∑ j, (L.slot j).b * (L.slot j).m) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ∧ ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover)) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover)) + Real.sqrt (2 * L.cover) / t) := by
  intro I E _ _ S L hL t ht
  set GE : Finset (I × Bool) :=
    Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ) with hGEdef
  set LT : Finset (I × Bool) :=
    Finset.univ.filter (fun j => (L.slot j).ℓ < t) with hLTdef
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hcount : (GE.card : ℝ) ≤ 2 * logp L.ret.p / t :=
    ((Conjectures.Bsd.ClosureHwEllBandwidthDiag L hL).2.2.1 t ht).2.1
  have hellbm : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ≤ Real.sqrt (2 * L.cover) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.1
  have hBge_le : (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) / t := by
    rw [le_div_iff₀ ht]
    calc (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) * t
        = ∑ j ∈ GE, t * ((L.slot j).b * (L.slot j).m) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ GE, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjℓ : t ≤ (L.slot j).ℓ :=
            (Finset.mem_filter.mp hj).2
          have heq : (L.slot j).ℓ * (L.slot j).b *
                (L.slot j).m =
              (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) := by
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right hjℓ (bm_nonneg _)
      _ ≤ ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
          Finset.sum_le_univ_sum_of_nonneg fun j =>
            mul_nonneg (mul_nonneg (L.slot j).pos.le
              (le_trans zero_le_one (L.slot j).bank_one))
              (L.slot j).weight.le
      _ ≤ Real.sqrt (2 * L.cover) := hellbm
  have hcauchy : (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      (GE.card : ℝ) *
        (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq GE
      (fun _ => (1 : ℝ))
      (fun j => (L.slot j).b * (L.slot j).m)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h
    exact h
  have hbm2_nonneg : (0 : ℝ) ≤
      ∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hBge_sq_count :
      (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) ^ 2 ≤
        (2 * logp L.ret.p / t) *
          (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) :=
    hcauchy.trans (mul_le_mul_of_nonneg_right hcount
      hbm2_nonneg)
  have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) :=
    (Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL).1
  have hdiag_nonneg : ∀ j : I × Bool,
      (0 : ℝ) ≤ (L.slot j).diag L.d := by
    intro j
    have h := diag_ge (L.slot j) L.d (le_refl (L.slot j).ℓ)
    have hlog_pos : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    have hterm : (0 : ℝ) ≤ (L.slot j).ℓ * Real.log 200 *
        ((L.slot j).b * (L.slot j).m) ^ 2 :=
      mul_nonneg (mul_nonneg (L.slot j).pos.le hlog_pos.le)
        (sq_nonneg _)
    linarith only [h, hterm]
  have hbm2_le : (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (L.cost / (L.d.N : ℝ)) / (t * Real.log 200) := by
    have hlog_pos : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    rw [le_div_iff₀ (mul_pos ht hlog_pos)]
    calc (∑ j ∈ GE, ((L.slot j).b * (L.slot j).m) ^ 2) *
          (t * Real.log 200)
        = ∑ j ∈ GE, t * Real.log 200 *
            ((L.slot j).b * (L.slot j).m) ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ GE, (L.slot j).diag L.d := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact diag_ge (L.slot j) L.d
            (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j, (L.slot j).diag L.d :=
          Finset.sum_le_univ_sum_of_nonneg hdiag_nonneg
      _ ≤ L.cost / (L.d.N : ℝ) := hdiag_sum
  have hcount_nonneg : (0 : ℝ) ≤ 2 * logp L.ret.p / t :=
    div_nonneg (by linarith only [hlogp]) ht.le
  have hBge_sq_cost :
      (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) ^ 2 ≤
        (2 * logp L.ret.p / t) *
          ((L.cost / (L.d.N : ℝ)) / (t * Real.log 200)) :=
    hBge_sq_count.trans (mul_le_mul_of_nonneg_left hbm2_le
      hcount_nonneg)
  have hsplit : (∑ j, (L.slot j).b * (L.slot j).m) =
      (∑ j ∈ LT, (L.slot j).b * (L.slot j).m) +
        (∑ j ∈ GE, (L.slot j).b * (L.slot j).m) := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (I × Bool))
      (fun j => (L.slot j).ℓ < t)
      (fun j => (L.slot j).b * (L.slot j).m)
    have hnot : Finset.univ.filter
          (fun j => ¬ (L.slot j).ℓ < t) = GE := by
      refine Finset.filter_congr fun j _ => ?_
      simp only [not_lt]
    rw [hnot] at h
    linarith only [h]
  refine ⟨hcount, hBge_le, hBge_sq_count, hbm2_le, hBge_sq_cost,
    hsplit, fun ε hε hge => ?_⟩
  have hterm := (Conjectures.Bsd.ClosureHwTerminateLayersMinell
    L hL t ht).2 ε hε hge
  obtain ⟨n, -, -, -, -, -, -, hBt⟩ := hterm
  refine ⟨hBt, ?_⟩
  rw [hsplit]
  linarith only [hBt, hBge_le]
