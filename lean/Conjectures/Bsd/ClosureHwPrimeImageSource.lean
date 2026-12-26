import Mathlib
import Conjectures.Bsd.ClosureHwLegalInjectiveRoute
import Conjectures.Bsd.ClosureHwBudgetsSharp2logp

/- Step prime image cardinality source audit.
A finite set containing every step prime, or a
weight floor with a weight sum bound, bounds
the image cardinality; a logp floor with a
shift cap gives the weight floor, and the logp
sum over the image is at most the step logp
sum.  Without such a restriction no bound is
produced.  Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwPrimeImageSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ T : Finset Nat.Primes, (∀ a : E, (L.step a).q.1 ∈ T) → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ (T.card : ℝ) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 * (T.card : ℝ)) ∧ (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) ∧ (∀ δ B : ℝ, 0 < δ → (∀ a : E, δ ≤ Conjectures.Bsd.SeedTests.Window.weight (L.step a).q) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q) ≤ B → ((Finset.univ : Finset E).card : ℝ) ≤ B / δ ∧ (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ B / δ) ∧ (∀ δ U : ℝ, 0 < δ → (∀ a : E, δ ≤ Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1 ∧ Conjectures.Bsd.SeedTests.Window.shift (L.step a).q ≤ U) → ∀ a : E, δ * Real.exp (-U / 2) ≤ Conjectures.Bsd.SeedTests.Window.weight (L.step a).q) ∧ (∑ p ∈ (Finset.univ.image (fun a : E => (L.step a).q.1)), Conjectures.Bsd.SeedTests.Window.logp p) ≤ (∑ a, Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1) ∧ (∀ δ : ℝ, 0 < δ → (∀ p ∈ (Finset.univ.image (fun a : E => (L.step a).q.1)), δ ≤ Conjectures.Bsd.SeedTests.Window.logp p) → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) * δ ≤ (∑ a, Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1) ∧ (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ (∑ a, Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1) / δ) ∧ ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → (∀ T : Finset Nat.Primes, (∀ a : E, (L.step a).q.1 ∈ T) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (T.card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K)) ∧ (∀ δ B : ℝ, 0 < δ → (∀ a : E, δ ≤ Conjectures.Bsd.SeedTests.Window.weight (L.step a).q) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q) ≤ B → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ (B / δ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K))) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨-, -, -, -, -, hcardE, hfn⟩ :=
    Conjectures.Bsd.ClosureHwLegalInjectiveRoute L hL
  have himg_le : ∀ T : Finset Nat.Primes,
      (∀ a : E, (L.step a).q.1 ∈ T) →
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤
        (T.card : ℝ) := by
    intro T hT
    have hsub : Finset.univ.image (fun a : E => (L.step a).q.1) ⊆ T := by
      intro p hp
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
      exact hT a
    exact_mod_cast Finset.card_le_card hsub
  have himg_cardE :
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤
        ((Finset.univ : Finset E).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  have hweight_bound : ∀ δ B : ℝ, 0 < δ →
      (∀ a : E, δ ≤ weight (L.step a).q) →
      (∑ a, weight (L.step a).q) ≤ B →
      ((Finset.univ : Finset E).card : ℝ) ≤ B / δ ∧
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ B / δ := by
    intro δ B hδ hfloor hsum
    have h1 : ((Finset.univ : Finset E).card : ℝ) * δ ≤ B := by
      have h2 : ((Finset.univ : Finset E).card : ℝ) * δ =
          ∑ _a : E, δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [h2]
      exact le_trans
        (Finset.sum_le_sum fun a _ => hfloor a) hsum
    have h3 : ((Finset.univ : Finset E).card : ℝ) ≤ B / δ :=
      (le_div_iff₀ hδ).mpr h1
    exact ⟨h3, le_trans himg_cardE h3⟩
  have hshift_floor : ∀ δ U : ℝ, 0 < δ →
      (∀ a : E, δ ≤ logp (L.step a).q.1 ∧ shift (L.step a).q ≤ U) →
      ∀ a : E, δ * Real.exp (-U / 2) ≤ weight (L.step a).q := by
    intro δ U hδ h a
    have hw : weight (L.step a).q =
        logp (L.step a).q.1 * Real.exp (-shift (L.step a).q / 2) := rfl
    rw [hw]
    have hexp : Real.exp (-U / 2) ≤
        Real.exp (-shift (L.step a).q / 2) :=
      Real.exp_le_exp.mpr (by linarith only [(h a).2])
    exact mul_le_mul (h a).1 hexp (Real.exp_pos _).le
      (le_trans hδ.le (h a).1)
  have hlogp_sum :
      (∑ p ∈ Finset.univ.image (fun a : E => (L.step a).q.1),
        logp p) ≤ ∑ a, logp (L.step a).q.1 := by
    have hfiber : (∑ a, logp (L.step a).q.1) =
        ∑ p ∈ Finset.univ.image (fun a : E => (L.step a).q.1),
          ∑ a ∈ Finset.univ.filter
            (fun a : E => (L.step a).q.1 = p), logp (L.step a).q.1 := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro a _
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    rw [hfiber]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨a0, -, ha0⟩ := Finset.mem_image.mp hp
    have hmem : a0 ∈ Finset.univ.filter
        (fun a : E => (L.step a).q.1 = p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a0, ha0⟩
    have hsingle := Finset.single_le_sum
      (f := fun a : E => logp (L.step a).q.1)
      (fun a _ => (logp_pos (L.step a).q.1).le) hmem
    rw [ha0] at hsingle
    exact hsingle
  refine ⟨fun T hT => ⟨himg_le T hT, le_trans hcardE
      (mul_le_mul_of_nonneg_left (himg_le T hT)
        (sq_nonneg _))⟩,
    himg_cardE, hweight_bound, hshift_floor, hlogp_sum,
    fun δ hδ hfloor => ?_, fun K ε hK hcap hε hge hcover => ?_⟩
  · have h1 : (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) * δ ≤
        ∑ a, logp (L.step a).q.1 := by
      have h2 : (((Finset.univ.image
            (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) * δ =
          ∑ _p ∈ Finset.univ.image (fun a : E => (L.step a).q.1),
            δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [h2]
      exact le_trans
        (Finset.sum_le_sum fun p hp => hfloor p hp) hlogp_sum
    exact ⟨h1, (le_div_iff₀ hδ).mpr h1⟩
  · obtain ⟨-, -, hRb_img⟩ := hfn K ε hK hcap hε hge hcover
    obtain ⟨-, -, -, -, -, -, -, -, -, hRb_cardE, -, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwBudgetsSharp2logp L hL K ε hK hcap
        hε hge hcover
    have hcoef_nonneg : (0 : ℝ) ≤
        (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) :=
      mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (by norm_num))
        (mul_nonneg (Real.sqrt_nonneg 2) hK)
    constructor
    · intro T hT
      refine hRb_img.trans ?_
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (himg_le T hT)
          (sq_nonneg ((2 * logp L.ret.p) / ε))) hcoef_nonneg
      have heq1 : ((2 * logp L.ret.p) / ε) ^ 2 *
            (((Finset.univ.image
              (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) *
            (2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K) =
          (((2 * logp L.ret.p) / ε) ^ 2 *
            (((Finset.univ.image
              (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ)) *
            ((2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K)) := by ring
      have heq2 : ((2 * logp L.ret.p) / ε) ^ 2 * (T.card : ℝ) *
            (2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K) =
          (((2 * logp L.ret.p) / ε) ^ 2 * (T.card : ℝ)) *
            ((2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K)) := by ring
      linarith only [h, heq1, heq2]
    · intro δ B hδ hfloor hsum
      refine hRb_cardE.trans ?_
      have h := mul_le_mul_of_nonneg_right
        (hweight_bound δ B hδ hfloor hsum).1 hcoef_nonneg
      have heq1 : ((Finset.univ : Finset E).card : ℝ) *
            (2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K) =
          ((Finset.univ : Finset E).card : ℝ) *
            ((2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K)) := by ring
      have heq2 : (B / δ) * (2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K) =
          (B / δ) * ((2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 * K)) := by ring
      linarith only [h, heq1, heq2]
