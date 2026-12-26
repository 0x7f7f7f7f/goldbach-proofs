import Mathlib
import Conjectures.Bsd.ClosureHwPairBoolBtSplit
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwCostUpperSource

/- Pair cost source audit.  True slots share the
false taxLog, diag scales by the full gap factor
and lin and b m scale by the half gap factor, so
cost is a false slot sum and caps on false slots
alone give caps on every slot.  No uniform caps
are proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwPairCostSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ i : I, (L.slot (i, true)).taxLog L.d = (L.slot (i, false)).taxLog L.d ∧ (L.slot (i, true)).diag L.d = Real.exp (-L.ret.gap) * (L.slot (i, false)).diag L.d ∧ (L.slot (i, true)).lin L.d = Real.exp (-L.ret.gap / 2) * (L.slot (i, false)).lin L.d ∧ (L.slot (i, true)).b * (L.slot (i, true)).m = Real.exp (-L.ret.gap / 2) * ((L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (L.slot (i, true)).b * (L.slot (i, true)).m ≤ ((L.slot (i, false)).b * (L.slot (i, false)).m) / 2) ∧ L.cost = ∑ i, ((1 + Real.exp (-L.ret.gap)) * ((L.d.N : ℝ) * (L.slot (i, false)).diag L.d) + (1 + Real.exp (-L.ret.gap / 2)) * (L.slot (i, false)).lin L.d + 2 * L.d.fee) ∧ L.cost ≤ ∑ i, ((5 / 4) * ((L.d.N : ℝ) * (L.slot (i, false)).diag L.d) + (3 / 2) * (L.slot (i, false)).lin L.d + 2 * L.d.fee) ∧ (∀ K B : ℝ, 0 ≤ K → 0 ≤ B → (∀ i : I, (L.slot (i, false)).b * (L.slot (i, false)).m ≤ K) → (∀ i : I, (L.slot (i, false)).b ≤ B) → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B)) ∧ ∀ ε K B : ℝ, 0 < ε → 0 ≤ K → 0 ≤ B → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ i : I, (L.slot (i, false)).b * (L.slot (i, false)).m ≤ K) → (∀ i : I, (L.slot (i, false)).b ≤ B) → L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (L.d.η * ε))) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨-, -, -, -, he_half, -⟩ :=
    Conjectures.Bsd.ClosureHwPairBoolBtSplit L hL 1
      one_pos
  have he_pos : (0 : ℝ) < Real.exp (-L.ret.gap / 2) :=
    Real.exp_pos _
  have he2 : Real.exp (-L.ret.gap) =
      (Real.exp (-L.ret.gap / 2)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have he2_le : Real.exp (-L.ret.gap) ≤ 1 / 4 := by
    rw [he2]
    have h := pow_le_pow_left₀ he_pos.le he_half 2
    linarith only [h]
  have hpair : ∀ i : I,
      (L.slot (i, true)).taxLog L.d =
        (L.slot (i, false)).taxLog L.d ∧
        (L.slot (i, true)).diag L.d =
          Real.exp (-L.ret.gap) *
            (L.slot (i, false)).diag L.d ∧
        (L.slot (i, true)).lin L.d =
          Real.exp (-L.ret.gap / 2) *
            (L.slot (i, false)).lin L.d ∧
        (L.slot (i, true)).b * (L.slot (i, true)).m =
          Real.exp (-L.ret.gap / 2) *
            ((L.slot (i, false)).b *
              (L.slot (i, false)).m) ∧
        (L.slot (i, true)).b * (L.slot (i, true)).m ≤
          ((L.slot (i, false)).b *
            (L.slot (i, false)).m) / 2 := by
    intro i
    have hp := hL.pairs i
    have htax : (L.slot (i, true)).taxLog L.d =
        (L.slot (i, false)).taxLog L.d := by
      unfold Strip.taxLog
      rw [hp.ℓ]
    have hdiag : (L.slot (i, true)).diag L.d =
        Real.exp (-L.ret.gap) *
          (L.slot (i, false)).diag L.d := by
      unfold Strip.diag Strip.taxLog
      rw [hp.ℓ, hp.b, hp.m]
      have hexp : (Real.exp (-L.ret.gap / 2)) ^ 2 =
          Real.exp (-L.ret.gap) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have heq : ((L.slot (i, false)).b *
            ((L.slot (i, false)).m *
              Real.exp (-L.ret.gap / 2))) ^ 2 =
          ((L.slot (i, false)).b *
            (L.slot (i, false)).m) ^ 2 *
            Real.exp (-L.ret.gap) := by
        rw [mul_pow, mul_pow, hexp]
        ring
      rw [heq]
      ring
    have hlin : (L.slot (i, true)).lin L.d =
        Real.exp (-L.ret.gap / 2) *
          (L.slot (i, false)).lin L.d := by
      unfold Strip.lin Strip.tail
      rw [hp.ℓ, hp.b, hp.C, hp.m]
      ring
    have hbm : (L.slot (i, true)).b *
          (L.slot (i, true)).m =
        Real.exp (-L.ret.gap / 2) *
          ((L.slot (i, false)).b *
            (L.slot (i, false)).m) := by
      rw [hp.b, hp.m]
      ring
    have hbm_nonneg : (0 : ℝ) ≤
        (L.slot (i, false)).b * (L.slot (i, false)).m :=
      mul_nonneg
        (le_trans zero_le_one (L.slot (i, false)).bank_one)
        (L.slot (i, false)).weight.le
    refine ⟨htax, hdiag, hlin, hbm, ?_⟩
    rw [hbm]
    have h := mul_le_mul_of_nonneg_right he_half
      hbm_nonneg
    linarith only [h]
  have hcost_eq : L.cost = ∑ i,
      ((1 + Real.exp (-L.ret.gap)) *
          ((L.d.N : ℝ) * (L.slot (i, false)).diag L.d) +
        (1 + Real.exp (-L.ret.gap / 2)) *
          (L.slot (i, false)).lin L.d + 2 * L.d.fee) := by
    have hsum : L.cost =
        ∑ j, (L.slot j).cost L.d :=
      (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2
        L).2.2.2
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    have hcost_f : (L.slot (i, false)).cost L.d =
        (L.d.N : ℝ) * (L.slot (i, false)).diag L.d +
          (L.slot (i, false)).lin L.d + L.d.fee := rfl
    have hcost_t : (L.slot (i, true)).cost L.d =
        (L.d.N : ℝ) * (L.slot (i, true)).diag L.d +
          (L.slot (i, true)).lin L.d + L.d.fee := rfl
    rw [hcost_f, hcost_t, (hpair i).2.1, (hpair i).2.2.1]
    ring
  have hcost_le : L.cost ≤ ∑ i,
      ((5 / 4) * ((L.d.N : ℝ) *
          (L.slot (i, false)).diag L.d) +
        (3 / 2) * (L.slot (i, false)).lin L.d +
        2 * L.d.fee) := by
    rw [hcost_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag_nonneg : (0 : ℝ) ≤
        (L.slot (i, false)).diag L.d :=
      (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
        (L.slot (i, false)) L.d).2.2.2.1
    have hlin_nonneg : (0 : ℝ) ≤
        (L.slot (i, false)).lin L.d :=
      (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
        (L.slot (i, false)) L.d).2.2.2.2.1
    have hN_nonneg : (0 : ℝ) ≤ (L.d.N : ℝ) :=
      Nat.cast_nonneg _
    have h1 : (1 + Real.exp (-L.ret.gap)) *
          ((L.d.N : ℝ) * (L.slot (i, false)).diag L.d) ≤
        (5 / 4) * ((L.d.N : ℝ) *
          (L.slot (i, false)).diag L.d) :=
      mul_le_mul_of_nonneg_right (by linarith only [he2_le])
        (mul_nonneg hN_nonneg hdiag_nonneg)
    have h2 : (1 + Real.exp (-L.ret.gap / 2)) *
          (L.slot (i, false)).lin L.d ≤
        (3 / 2) * (L.slot (i, false)).lin L.d :=
      mul_le_mul_of_nonneg_right (by linarith only [he_half])
        hlin_nonneg
    linarith only [h1, h2]
  have hcaps : ∀ K B : ℝ, 0 ≤ K → 0 ≤ B →
      (∀ i : I, (L.slot (i, false)).b *
        (L.slot (i, false)).m ≤ K) →
      (∀ i : I, (L.slot (i, false)).b ≤ B) →
      (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧
        (∀ j : I × Bool, (L.slot j).b ≤ B) := by
    intro K B hK hB hcap hbcap
    constructor
    · intro ⟨i, b⟩
      cases b with
      | false => exact hcap i
      | true =>
        have h1 := (hpair i).2.2.2.2
        have h2 := hcap i
        linarith only [h1, h2, hK]
    · intro ⟨i, b⟩
      cases b with
      | false => exact hbcap i
      | true =>
        rw [(hL.pairs i).b]
        exact hbcap i
  refine ⟨hpair, hcost_eq, hcost_le, hcaps,
    fun ε K B hε hK hB hge hcap hbcap => ?_⟩
  obtain ⟨hcap_all, hbcap_all⟩ := hcaps K B hK hB hcap hbcap
  obtain ⟨-, -, -, -, hcost⟩ :=
    Conjectures.Bsd.ClosureHwCostUpperSource L hL
  exact hcost ε K B hε hK hB hge hcap_all hbcap_all
