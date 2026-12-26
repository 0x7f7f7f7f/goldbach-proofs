import Mathlib
import Conjectures.Bsd.ClosureHwBtDSplitJoint

/- Piecewise splice of the small ell eps
price with the large ell D absorption route.
Weight, D, Q and the ell weighted weight
split exactly, total weight is at most the
termination price plus sqrt (2 logp D) / t,
and its square splits likewise.  Eps and D
remain; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwEpsDPiecewiseJointAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

end ClosureHwEpsDPiecewiseJointAux

open ClosureHwEpsDPiecewiseJointAux in
theorem Conjectures.Bsd.ClosureHwEpsDPiecewiseJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t ε : ℝ, 0 < t → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∑ j, (L.slot j).b * (L.slot j).m) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) + (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), ((L.slot j).b * (L.slot j).m) ^ 2) + (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) + (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) + Real.sqrt (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) + Real.sqrt (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) / (ε * Real.log 200) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ t * ((L.cost / (L.d.N : ℝ)) / (ε * Real.log 200)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (1 / 10) * ((L.cost / (L.d.N : ℝ)) / (t * Real.log 200)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ t * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), ((L.slot j).b * (L.slot j).m) ^ 2) ∧ t * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) ^ 2 + 2 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)), (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ^ 2) := by
  intro I E _ _ S L hL t ε ht hε hge
  have ht_ne : t ≠ 0 := ht.ne'
  obtain ⟨hDsplit, hDlt, htQge, -, hQge, hDge_cost, hBge_sq,
    hBge, hElt, hEge, heps⟩ :=
    Conjectures.Bsd.ClosureHwBtDSplitJoint L hL t ht
  obtain ⟨hQlt_cost, hDlt_cost, hBlt, hW_le⟩ := heps ε hε hge
  have hGE_eq : (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)) =
      Finset.univ.filter (fun j => ¬ (L.slot j).ℓ < t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hsplit : ∀ f : I × Bool → ℝ,
      (∑ j, f j) = (∑ j ∈ Finset.univ.filter
          (fun j => (L.slot j).ℓ < t), f j) +
        (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ), f j) := by
    intro f
    rw [hGE_eq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => (L.slot j).ℓ < t) f).symm
  have hWsplit := hsplit (fun j => (L.slot j).b * (L.slot j).m)
  have hQsplit := hsplit (fun j => ((L.slot j).b * (L.slot j).m) ^ 2)
  have hEsplit := hsplit
    (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
  have hDge_le_D : (∑ j ∈ Finset.univ.filter
        (fun j => t ≤ (L.slot j).ℓ),
        (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun j =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hlogp_nonneg : (0 : ℝ) ≤ logp L.ret.p :=
    (logp_pos L.ret.p).le
  have hsqrt_mono : Real.sqrt (2 * logp L.ret.p *
        (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ≤
      Real.sqrt (2 * logp L.ret.p *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t := by
    rw [div_le_iff₀ ht]
    have hsqrtle : Real.sqrt (2 * logp L.ret.p *
          (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
            (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) ≤
        Real.sqrt (2 * logp L.ret.p *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDge_le_D
        (mul_nonneg (by norm_num) hlogp_nonneg))
    have heq : Real.sqrt (2 * logp L.ret.p *
            (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) /
          t * t =
        Real.sqrt (2 * logp L.ret.p *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) :=
      div_mul_cancel₀ _ ht_ne
    linarith only [hsqrtle, heq]
  have hW_le_D : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
          ((12 / ε) * Real.sqrt (2 * L.cover)) +
        Real.sqrt (2 * logp L.ret.p *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t :=
    hW_le.trans (by linarith only [hsqrt_mono])
  have hP_nonneg : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
      ((12 / ε) * Real.sqrt (2 * L.cover)) := by
    refine mul_nonneg ?_ (mul_nonneg ?_ (Real.sqrt_nonneg _))
    · have h := Real.exp_pos (-L.ret.gap / 2)
      linarith only [h]
    · exact div_nonneg (by norm_num) hε.le
  have hBlt_nonneg : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.filter
        (fun j => (L.slot j).ℓ < t), (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ => bm_nonneg _
  have hBge_nonneg : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.filter
        (fun j => t ≤ (L.slot j).ℓ), (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ => bm_nonneg _
  have hW_sq : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      2 * ((1 + Real.exp (-L.ret.gap / 2)) *
          ((12 / ε) * Real.sqrt (2 * L.cover))) ^ 2 +
        2 * (2 * logp L.ret.p *
          (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
            (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ^ 2 := by
    have h1 : (∑ j ∈ Finset.univ.filter
          (fun j => (L.slot j).ℓ < t), (L.slot j).b * (L.slot j).m) ^ 2 ≤
        ((1 + Real.exp (-L.ret.gap / 2)) *
          ((12 / ε) * Real.sqrt (2 * L.cover))) ^ 2 :=
      pow_le_pow_left₀ hBlt_nonneg hBlt 2
    have h2 : (∑ j ∈ Finset.univ.filter
          (fun j => t ≤ (L.slot j).ℓ), (L.slot j).b * (L.slot j).m) ^ 2 ≤
        (2 * logp L.ret.p *
          (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
            (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ^ 2 := by
      have heq : (2 * logp L.ret.p / t) *
            ((∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
              (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / t) =
          (2 * logp L.ret.p *
            (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
              (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ^ 2 := by
        field_simp <;> ring
      linarith only [hBge_sq, heq]
    have h3 : ((∑ j ∈ Finset.univ.filter
            (fun j => (L.slot j).ℓ < t), (L.slot j).b * (L.slot j).m) +
          (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
            (L.slot j).b * (L.slot j).m)) ^ 2 ≤
        2 * (∑ j ∈ Finset.univ.filter
            (fun j => (L.slot j).ℓ < t), (L.slot j).b * (L.slot j).m) ^ 2 +
          2 * (∑ j ∈ Finset.univ.filter
            (fun j => t ≤ (L.slot j).ℓ), (L.slot j).b * (L.slot j).m) ^ 2 := by
      have h := sq_nonneg ((∑ j ∈ Finset.univ.filter
            (fun j => (L.slot j).ℓ < t), (L.slot j).b * (L.slot j).m) -
          (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
            (L.slot j).b * (L.slot j).m))
      nlinarith only [h]
    rw [hWsplit]
    have heq : 2 * ((2 * logp L.ret.p *
          (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
            (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ^ 2) =
        2 * (2 * logp L.ret.p *
          (∑ j ∈ Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ),
            (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t ^ 2 := by
      ring
    linarith only [h1, h2, h3, heq]
  exact ⟨hWsplit, hDsplit, hQsplit, hEsplit, hBlt, hBge, hW_le,
    hW_le_D, hQlt_cost, hDlt_cost, hQge, hDge_cost, hElt, hEge,
    hDlt, htQge, hW_sq⟩
