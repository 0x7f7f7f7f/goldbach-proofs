import Mathlib
import Conjectures.Bsd.ClosureHwRbDCoverJoint
import Conjectures.Bsd.ClosureHwKernelPatchCount

/- Source audit for the Omega cap in the Rb
bound.  The step weight is logp times an
exponential in the shift, and logp is at most
the shift, so the weight is at most 2 exp (-1)
with no outside input.  H, the step count
and D or K remain; uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwOmegaWeightSourceAux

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

end ClosureHwOmegaWeightSourceAux

open ClosureHwOmegaWeightSourceAux in
theorem Conjectures.Bsd.ClosureHwOmegaWeightSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ a : E, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q ≤ (2 * Real.exp (-1)) ∧ Conjectures.Bsd.SeedTests.Window.weight (L.step a).q ≤ 1 ∧ Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1 ≤ Conjectures.Bsd.SeedTests.Window.shift (L.step a).q ∧ Conjectures.Bsd.SeedTests.Window.weight (L.step a).q = Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1 * Real.exp (-Conjectures.Bsd.SeedTests.Window.shift (L.step a).q / 2)) ∧ ∀ H : ℝ, L.d.η ^ 2 ≤ H → 0 ≤ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (3 + 2 * H / 3) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (0 < L.cover → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (3 + 2 * H / 3) * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover)) ∧ ∀ K : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < L.cover → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (3 + 2 * H / 3) * (Real.sqrt 2 * K)) := by
  intro I E _ _ S L hL
  refine ⟨fun a => weight_le (L.step a).q, fun H hη => ?_⟩
  have hΩ : (0 : ℝ) ≤ 2 * Real.exp (-1) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  obtain ⟨h0, hRb, hratio, -, hK⟩ :=
    Conjectures.Bsd.ClosureHwRbDCoverJoint L hL
      (2 * Real.exp (-1)) H hΩ
      (fun a => (weight_le (L.step a).q).1) hη
  exact ⟨h0, hRb, hratio, hK⟩
