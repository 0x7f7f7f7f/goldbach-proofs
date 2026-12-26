import Mathlib
import Conjectures.Bsd.ClosureHwKConcentrationConditional
import Conjectures.Bsd.ClosureHwRbDCoverJoint
import Conjectures.Bsd.ClosureHwFalseCountLogpEps
import Conjectures.Bsd.ClosureHwEpsDPiecewiseJoint
import Conjectures.Bsd.ClosureHwKernelPatchCount

/- Complete conditional Budgets assembly with
a minimized hypothesis list.  Only the bm cap
K, the false ell floor eps and cover positivity
are assumed; Omega and H are eliminated
unconditionally.  This is a conditional
assembly; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBudgetsConditionalAssemblyAux

lemma weight_le (q : PPIdx) :
    weight q ≤ 2 * Real.exp (-1) ∧ weight q ≤ 1 ∧
      logp q.1 ≤ shift q ∧
      weight q = logp q.1 * Real.exp (-shift q / 2) := by
  have hshift : logp q.1 ≤ shift q :=
    ClosureHwKernelPatchCountAux.logp_le_shift q
  have hw : weight q = logp q.1 * Real.exp (-shift q / 2) := rfl
  have hexp_pos : (0 : ℝ) < Real.exp (-shift q / 2) :=
    Real.exp_pos _
  have h1 : logp q.1 * Real.exp (-shift q / 2) ≤
      shift q * Real.exp (-shift q / 2) :=
    mul_le_mul_of_nonneg_right hshift hexp_pos.le
  have h2 : shift q / 2 ≤ Real.exp (shift q / 2 - 1) := by
    have h := Real.add_one_le_exp (shift q / 2 - 1)
    linarith only [h]
  have h3 := mul_le_mul_of_nonneg_right h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hexp_pos.le)
  have heq1 : shift q / 2 * (2 * Real.exp (-shift q / 2)) =
      shift q * Real.exp (-shift q / 2) := by ring
  have heq2 : Real.exp (shift q / 2 - 1) *
        (2 * Real.exp (-shift q / 2)) = 2 * Real.exp (-1) := by
    rw [show Real.exp (shift q / 2 - 1) *
          (2 * Real.exp (-shift q / 2)) =
        2 * (Real.exp (shift q / 2 - 1) *
          Real.exp (-shift q / 2)) by ring, ← Real.exp_add]
    congr 1
    congr 1
    ring
  have hle : weight q ≤ 2 * Real.exp (-1) := by
    linarith only [hw, h1, h3, heq1, heq2]
  have hle1 : weight q ≤ 1 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith only [h]
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hneg : Real.exp (-1) = (Real.exp 1)⁻¹ :=
      Real.exp_neg 1
    have h2e : 2 * Real.exp (-1) ≤ 1 := by
      rw [hneg, mul_inv_le_iff₀ hpos]
      linarith only [hexp1]
    linarith only [hle, h2e]
  exact ⟨hle, hle1, hshift, hw⟩

lemma card_eq {I : Type} [Fintype I] :
    ((Finset.univ : Finset (I × Bool)).card : ℝ) =
      2 * ((Finset.univ : Finset I).card : ℝ) := by
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool]
  push_cast
  ring

end ClosureHwBudgetsConditionalAssemblyAux

open ClosureHwBudgetsConditionalAssemblyAux in
theorem Conjectures.Bsd.ClosureHwBudgetsConditionalAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ^ 2 ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∀ t : ℝ, 0 < t → (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) + Real.sqrt (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) / t) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) := by
  intro I E _ _ S L hL K ε hK hcap hε hge hcover
  obtain ⟨-, -, hD_ratio, -, hW_card, hQ_card, hE_le, hE_sq,
    hlogD, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL K hK
      hcap
  have heta_sq : L.d.η ^ 2 ≤ 1 / 100 := by
    nlinarith only [L.d.jitter, L.d.small]
  have hΩ : (0 : ℝ) ≤ 2 * Real.exp (-1) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  obtain ⟨-, hRb, -, -, hKrb⟩ :=
    Conjectures.Bsd.ClosureHwRbDCoverJoint L hL
      (2 * Real.exp (-1)) (1 / 100) hΩ
      (fun a => (weight_le (L.step a).q).1) heta_sq
  have hcoef : (3 : ℝ) + 2 * (1 / 100) / 3 = 451 / 150 := by
    norm_num
  rw [hcoef] at hRb hKrb
  obtain ⟨-, hcount, -, -, -, -, hεQ, -, -, -, hC⟩ :=
    Conjectures.Bsd.ClosureHwFalseCountLogpEps L hL ε hε hge
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (4 * logp L.ret.p) / ε := by
    have h := mul_le_mul_of_nonneg_left hcount
      (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * ((2 * logp L.ret.p) / ε) =
        (4 * logp L.ret.p) / ε := by
      field_simp
      ring
    linarith only [card_eq (I := I), h, heq]
  have hεW : ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((4 * logp L.ret.p) / ε) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
    hC _ hcard
  have hW_t : ∀ t : ℝ, 0 < t →
      (∑ j, (L.slot j).b * (L.slot j).m) ≤
        (1 + Real.exp (-L.ret.gap / 2)) *
            ((12 / ε) * Real.sqrt (2 * L.cover)) +
          Real.sqrt (2 * logp L.ret.p *
            (∑ j, (L.slot j).ℓ *
              ((L.slot j).b * (L.slot j).m) ^ 2)) / t := by
    intro t ht
    obtain ⟨-, -, -, -, -, -, -, hW, -, -, -, -, -, -, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwEpsDPiecewiseJoint L hL t ε ht hε
        hge
    exact hW
  exact ⟨hD_ratio hcover, hQ_card, hW_card, hRb,
    hKrb K hK hcap hcover, hcard, hεW, hW_t, hlogD, hE_le,
    hE_sq, hεQ⟩
