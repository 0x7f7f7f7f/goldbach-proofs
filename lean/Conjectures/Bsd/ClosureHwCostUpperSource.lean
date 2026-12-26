import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwCardFeeCostTradeoff
import Conjectures.Bsd.ClosureHwEllMomentRatio

/- Cost upper bound source audit.  Cost splits
exactly into N times the diag sum, the lin sum and
the slot count times fee.  A cap K on b m, a cap T
on taxLog and a cap B on b therefore bound cost and
cost over N, and an all slot ell floor eps bounds
taxLog by log (2 N / (eta eps)).  No such caps are
proved for real layouts and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCostUpperSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.cost = (L.d.N : ℝ) * (∑ j, (L.slot j).diag L.d) + (∑ j, (L.slot j).lin L.d) + ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ∧ L.cost / (L.d.N : ℝ) = (∑ j, (L.slot j).diag L.d) + (∑ j, (L.slot j).lin L.d) / (L.d.N : ℝ) + ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee / (L.d.N : ℝ) ∧ (∀ K T B : ℝ, 0 ≤ K → 0 ≤ T → 0 ≤ B → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ T) → (∀ j : I × Bool, (L.slot j).b ≤ B) → (∑ j, (L.slot j).diag L.d) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10) ∧ (∑ j, (L.slot j).lin L.d) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (K * (B / (L.d.N : ℝ) + 2) / 10) ∧ L.cost ≤ (L.d.N : ℝ) * (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10)) + ((Finset.univ : Finset (I × Bool)).card : ℝ) * (K * (B / (L.d.N : ℝ) + 2) / 10) + ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * T) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ (∀ ε : ℝ, 0 < ε → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → ∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * ε))) ∧ ∀ ε K B : ℝ, 0 < ε → 0 ≤ K → 0 ≤ B → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → (∀ j : I × Bool, (L.slot j).b ≤ B) → L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (2 * (L.d.N : ℝ) / (L.d.η * ε))) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) := by
  intro I E _ _ S L hL
  classical
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    have h := L.d.pos
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h)
  have hcard_nonneg :
      (0 : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
    Nat.cast_nonneg _
  obtain ⟨-, -, hfee_le, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L
  have hslot_cost : ∀ j : I × Bool,
      (L.slot j).cost L.d =
        (L.d.N : ℝ) * (L.slot j).diag L.d +
          (L.slot j).lin L.d + L.d.fee :=
    fun j =>
      (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
        (L.slot j) L.d).2.2.2.2.2.2
  have hcost_sum : L.cost =
      ∑ j, (L.slot j).cost L.d :=
    (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2 L).2.2.2
  have hdecomp : L.cost =
      (L.d.N : ℝ) * (∑ j, (L.slot j).diag L.d) +
        (∑ j, (L.slot j).lin L.d) +
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee := by
    rw [hcost_sum]
    simp only [hslot_cost, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hdecompN : L.cost / (L.d.N : ℝ) =
      (∑ j, (L.slot j).diag L.d) +
        (∑ j, (L.slot j).lin L.d) / (L.d.N : ℝ) +
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee / (L.d.N : ℝ) := by
    rw [hdecomp]
    field_simp [hN_pos.ne']
  have hbm_nonneg : ∀ j : I × Bool,
      0 ≤ (L.slot j).b * (L.slot j).m := by
    intro j
    have hb : (0 : ℝ) ≤ (L.slot j).b :=
      le_trans zero_le_one (L.slot j).bank_one
    exact mul_nonneg hb (L.slot j).weight.le
  have hdiag_eq : ∀ j : I × Bool,
      (L.slot j).diag L.d =
        (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
          (L.slot j).taxLog L.d := by
    intro j
    unfold Strip.diag
    ring
  have htail_le : ∀ j : I × Bool, (L.slot j).tail ≤ 1 := by
    intro j
    unfold Strip.tail
    rw [inv_le_one_iff₀]
    right
    nlinarith only [(L.slot j).clip]
  have htail_nonneg : ∀ j : I × Bool,
      0 ≤ (L.slot j).tail := by
    intro j
    unfold Strip.tail
    exact inv_nonneg.mpr
      (pow_nonneg (by linarith only [(L.slot j).clip]) 2)
  have hsqrt_eta : Real.sqrt L.d.η ≤ 1 := by
    have hη : L.d.η ≤ 1 := le_trans L.d.small (by norm_num)
    calc Real.sqrt L.d.η ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt hη
      _ = 1 := Real.sqrt_one
  have hupper : ∀ K T B : ℝ, 0 ≤ K → 0 ≤ T → 0 ≤ B →
      (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) →
      (∀ j : I × Bool,
        0 ≤ (L.slot j).taxLog L.d ∧
          (L.slot j).taxLog L.d ≤ T) →
      (∀ j : I × Bool, (L.slot j).b ≤ B) →
      (∑ j, (L.slot j).diag L.d) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (K ^ 2 * T / 10) ∧
        (∑ j, (L.slot j).lin L.d) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (K * (B / (L.d.N : ℝ) + 2) / 10) ∧
        L.cost ≤ (L.d.N : ℝ) *
            (((Finset.univ : Finset (I × Bool)).card : ℝ) *
              (K ^ 2 * T / 10)) +
            ((Finset.univ : Finset (I × Bool)).card : ℝ) *
              (K * (B / (L.d.N : ℝ) + 2) / 10) +
            ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧
        L.cost / (L.d.N : ℝ) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            ((K ^ 2 * T) / 10 +
              (K * (B / (L.d.N : ℝ) + 2)) /
                (10 * (L.d.N : ℝ)) +
              1 / (L.d.N : ℝ)) := by
    intro K T B hK hT hB hcap htax hbcap
    have hdiag_slot : ∀ j : I × Bool,
        (L.slot j).diag L.d ≤ K ^ 2 * T / 10 := by
      intro j
      rw [hdiag_eq j]
      have h1 : (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d ≤
          (1 / 10) * K ^ 2 * T := by
        exact mul_le_mul
          (mul_le_mul (L.slot j).short
            (pow_le_pow_left₀ (hbm_nonneg j) (hcap j) 2)
            (sq_nonneg _) (by norm_num))
          (htax j).2 (htax j).1
          (mul_nonneg (by norm_num) (sq_nonneg K))
      have heq : (1 / 10 : ℝ) * K ^ 2 * T =
          K ^ 2 * T / 10 := by ring
      linarith only [h1, heq]
    have hlin_slot : ∀ j : I × Bool,
        (L.slot j).lin L.d ≤
          K * (B / (L.d.N : ℝ) + 2) / 10 := by
      intro j
      have hlin_eq : (L.slot j).lin L.d =
          (L.slot j).ℓ * (L.slot j).m * (L.slot j).b *
            ((L.slot j).b / (L.d.N : ℝ) + (L.slot j).tail +
              Real.sqrt L.d.η) := rfl
      rw [hlin_eq]
      have hb_nonneg : (0 : ℝ) ≤ (L.slot j).b :=
        le_trans zero_le_one (L.slot j).bank_one
      have hcoef_nonneg : (0 : ℝ) ≤
          (L.slot j).ℓ * (L.slot j).m * (L.slot j).b :=
        mul_nonneg (mul_nonneg (L.slot j).pos.le
          (L.slot j).weight.le) hb_nonneg
      have hcoef_le : (L.slot j).ℓ * (L.slot j).m *
            (L.slot j).b ≤ (1 / 10) * K := by
        have heq : (L.slot j).ℓ * (L.slot j).m *
              (L.slot j).b =
            (L.slot j).ℓ *
              ((L.slot j).b * (L.slot j).m) := by ring
        rw [heq]
        exact mul_le_mul (L.slot j).short (hcap j)
          (hbm_nonneg j) (by norm_num)
      have hfactor_nonneg : (0 : ℝ) ≤
          (L.slot j).b / (L.d.N : ℝ) + (L.slot j).tail +
            Real.sqrt L.d.η := by
        have h1 : (0 : ℝ) ≤
            (L.slot j).b / (L.d.N : ℝ) :=
          div_nonneg hb_nonneg hN_pos.le
        linarith only [h1, htail_nonneg j,
          Real.sqrt_nonneg L.d.η]
      have hfactor_le :
          (L.slot j).b / (L.d.N : ℝ) + (L.slot j).tail +
              Real.sqrt L.d.η ≤
            B / (L.d.N : ℝ) + 2 := by
        have h1 : (L.slot j).b / (L.d.N : ℝ) ≤
            B / (L.d.N : ℝ) := by
          rw [div_le_div_iff_of_pos_right hN_pos]
          exact hbcap j
        linarith only [h1, htail_le j, hsqrt_eta]
      have hB2_nonneg : (0 : ℝ) ≤ B / (L.d.N : ℝ) + 2 := by
        have h1 : (0 : ℝ) ≤ B / (L.d.N : ℝ) :=
          div_nonneg hB hN_pos.le
        linarith only [h1]
      have h1 := mul_le_mul hcoef_le hfactor_le
        hfactor_nonneg (mul_nonneg (by norm_num) hK)
      have heq : (1 / 10 : ℝ) * K *
            (B / (L.d.N : ℝ) + 2) =
          K * (B / (L.d.N : ℝ) + 2) / 10 := by ring
      linarith only [h1, heq]
    have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (K ^ 2 * T / 10) := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => hdiag_slot j)
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have hlin_sum : (∑ j, (L.slot j).lin L.d) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (K * (B / (L.d.N : ℝ) + 2) / 10) := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => hlin_slot j)
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have hfee_sum :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            L.d.fee ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hfee_le
        hcard_nonneg
      rwa [mul_one] at h
    have hcost_le : L.cost ≤ (L.d.N : ℝ) *
          (((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (K ^ 2 * T / 10)) +
          ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (K * (B / (L.d.N : ℝ) + 2) / 10) +
          ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
      rw [hdecomp]
      have h1 := mul_le_mul_of_nonneg_left hdiag_sum
        hN_pos.le
      linarith only [h1, hlin_sum, hfee_sum]
    refine ⟨hdiag_sum, hlin_sum, hcost_le, ?_⟩
    rw [hdecompN]
    have hlin_div : (∑ j, (L.slot j).lin L.d) /
          (L.d.N : ℝ) ≤
        (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (K * (B / (L.d.N : ℝ) + 2) / 10)) /
            (L.d.N : ℝ) := by
      rw [div_le_div_iff_of_pos_right hN_pos]
      exact hlin_sum
    have hfee_div :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            L.d.fee / (L.d.N : ℝ) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) /
            (L.d.N : ℝ) := by
      rw [div_le_div_iff_of_pos_right hN_pos]
      exact hfee_sum
    have heq :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            ((K ^ 2 * T) / 10 +
              (K * (B / (L.d.N : ℝ) + 2)) /
                (10 * (L.d.N : ℝ)) +
              1 / (L.d.N : ℝ)) =
          ((Finset.univ : Finset (I × Bool)).card : ℝ) *
              (K ^ 2 * T / 10) +
            (((Finset.univ : Finset (I × Bool)).card : ℝ) *
              (K * (B / (L.d.N : ℝ) + 2) / 10)) /
                (L.d.N : ℝ) +
            ((Finset.univ : Finset (I × Bool)).card : ℝ) /
              (L.d.N : ℝ) := by
      field_simp [hN_pos.ne']
    linarith only [hdiag_sum, hlin_div, hfee_div, heq]
  have htax_bound : ∀ ε : ℝ, 0 < ε →
      (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) →
      ∀ j : I × Bool,
        0 ≤ (L.slot j).taxLog L.d ∧
          (L.slot j).taxLog L.d ≤
            Real.log (2 * (L.d.N : ℝ) / (L.d.η * ε)) := by
    intro ε hε hfloor j
    have hη : 0 < L.d.η := L.d.jitter
    have htax_eq : (L.slot j).taxLog L.d =
        Real.log (2 * (L.d.N : ℝ) /
          (L.d.η * (L.slot j).ℓ)) := by
      unfold Strip.taxLog
      congr 1
    constructor
    · rw [htax_eq]
      apply Real.log_nonneg
      rw [le_div_iff₀ (mul_pos hη (L.slot j).pos)]
      have h1 : L.d.η * (L.slot j).ℓ ≤ 1 / 100 := by
        calc L.d.η * (L.slot j).ℓ ≤ (1 / 10) * (1 / 10) :=
              mul_le_mul L.d.small (L.slot j).short
                (L.slot j).pos.le (by norm_num)
          _ = 1 / 100 := by norm_num
      have hN1 : (1 : ℝ) ≤ (L.d.N : ℝ) := by
        exact_mod_cast L.d.pos
      linarith only [h1, hN1]
    · rw [htax_eq]
      apply Real.log_le_log _ _
      · apply div_pos (by positivity)
        exact mul_pos hη (L.slot j).pos
      · exact div_le_div_of_nonneg_left (by positivity)
          (mul_pos hη hε)
          (mul_le_mul_of_nonneg_left (hfloor j) hη.le)
  refine ⟨hdecomp, hdecompN, hupper, htax_bound,
    fun ε K B hε hK hB hfloor hcap hbcap => ?_⟩
  have hcost : L.cost / (L.d.N : ℝ) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          ((K ^ 2 *
              Real.log (2 * (L.d.N : ℝ) / (L.d.η * ε))) / 10 +
            (K * (B / (L.d.N : ℝ) + 2)) /
              (10 * (L.d.N : ℝ)) +
            1 / (L.d.N : ℝ)) := by
    by_cases hJ : Nonempty (I × Bool)
    · obtain ⟨j0⟩ := hJ
      have hT_nonneg : (0 : ℝ) ≤
          Real.log (2 * (L.d.N : ℝ) / (L.d.η * ε)) :=
        (htax_bound ε hε hfloor j0).1.trans
          (htax_bound ε hε hfloor j0).2
      exact (hupper K
        (Real.log (2 * (L.d.N : ℝ) / (L.d.η * ε))) B
        hK hT_nonneg hB hcap
        (fun j => htax_bound ε hε hfloor j) hbcap).2.2.2
    · have hempty : IsEmpty (I × Bool) :=
        ⟨fun j => hJ ⟨j⟩⟩
      have hcard0 :
          ((Finset.univ : Finset (I × Bool)).card : ℝ) = 0 := by
        simp [Finset.card_univ]
      have hcost0 : L.cost = 0 := by
        rw [hdecomp, hcard0]
        simp
      rw [hcost0, hcard0]
      simp
  have hfalse : ∀ i : I, ε ≤ (L.slot (i, false)).ℓ :=
    fun i => hfloor (i, false)
  obtain ⟨-, hcardε, hsumℓ, -, -, -, -, -, -, -, -, -, -,
    -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hfalse
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    (le_div_iff₀ hε).mpr (le_trans hcardε hsumℓ)
  exact ⟨hcost, hcard⟩
