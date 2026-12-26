import Mathlib
import Conjectures.Bsd.ClosureHwLegalInjectiveRoute
import Conjectures.Bsd.ClosureHwEllMomentRatio

/- S step count audit.  Legal edges put every step
prime in S away from the return prime, so finite S
bounds the image cardinal and hence the step count
by slot count squared times the cardinal of S, one
less when the return prime lies in S.  A logp cap
on S bounds the image and step logp sums.  Finite
S is not proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSStepCount :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ a : E, (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p) ∧ (S.Finite → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ (S.ncard : ℝ) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 * (S.ncard : ℝ) ∧ (L.ret.p ∈ S → ((Finset.univ : Finset E).card : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 * ((S.ncard : ℝ) - 1))) ∧ (∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → S.Finite → ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (S.ncard : ℝ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ∧ (∀ U : ℝ, 0 ≤ U → S.Finite → (∀ p ∈ S, Conjectures.Bsd.SeedTests.Window.logp p ≤ U) → (∑ p ∈ (Finset.univ.image (fun a : E => (L.step a).q.1)), Conjectures.Bsd.SeedTests.Window.logp p) ≤ (S.ncard : ℝ) * U ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.logp (L.step a).q.1) ≤ ((Finset.univ : Finset E).card : ℝ) * U) ∧ ∀ U : ℝ, 0 ≤ U → (∀ a : E, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q ≤ U) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q) ≤ ((Finset.univ : Finset E).card : ℝ) * U) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨-, hedges, -, -, -, hcardE, -⟩ :=
    Conjectures.Bsd.ClosureHwLegalInjectiveRoute L hL
  have hmem : ∀ p ∈ Finset.univ.image
        (fun a : E => (L.step a).q.1),
      p ∈ S ∧ p ≠ L.ret.p := by
    intro p hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    exact hedges a
  have himg_le : S.Finite →
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤
        (S.ncard : ℝ) := by
    intro hS
    have hsub : (↑(Finset.univ.image
          (fun a : E => (L.step a).q.1)) :
        Set Nat.Primes) ⊆ S := by
      intro p hp
      exact (hmem p (Finset.mem_coe.mp hp)).1
    have h := Set.ncard_le_ncard hsub hS
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have himg_succ : S.Finite → L.ret.p ∈ S →
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) + 1 ≤
        (S.ncard : ℝ) := by
    intro hS hret
    have hsub2 : (↑(insert L.ret.p (Finset.univ.image
          (fun a : E => (L.step a).q.1))) :
        Set Nat.Primes) ⊆ S := by
      intro p hp
      rw [Finset.coe_insert, Set.mem_insert_iff] at hp
      rcases hp with rfl | hp
      · exact hret
      · exact (hmem p (Finset.mem_coe.mp hp)).1
    have h := Set.ncard_le_ncard hsub2 hS
    rw [Set.ncard_coe_finset] at h
    have hnotmem : L.ret.p ∉ Finset.univ.image
        (fun a : E => (L.step a).q.1) := by
      intro hmem2
      exact (hmem L.ret.p hmem2).2 rfl
    rw [Finset.card_insert_of_notMem hnotmem] at h
    have h2 : (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card + 1 : ℕ) : ℝ) ≤
        (S.ncard : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith only [h2]
  have hcard_sq_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 :=
    sq_nonneg _
  refine ⟨hedges, fun hS => ⟨himg_le hS,
      le_trans hcardE
        (mul_le_mul_of_nonneg_left (himg_le hS)
          hcard_sq_nonneg),
      fun hret => ?_⟩,
    fun ε hε hge hS => ?_,
    fun U hU hS hcap => ⟨?_, ?_⟩,
    fun U hU hcap => ?_⟩
  · have hM : (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤
        (S.ncard : ℝ) - 1 := by
      have h := himg_succ hS hret
      linarith only [h]
    exact le_trans hcardE
      (mul_le_mul_of_nonneg_left hM hcard_sq_nonneg)
  · obtain ⟨-, hcardε, hsumℓ, -, -, -, -, -, -, -, -, -,
      -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
    have hcard :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
          (2 * logp L.ret.p) / ε :=
      (le_div_iff₀ hε).mpr (le_trans hcardε hsumℓ)
    have hcard_nonneg : (0 : ℝ) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
      Nat.cast_nonneg _
    have h1 : ((Finset.univ : Finset E).card : ℝ) ≤
        ((2 * logp L.ret.p) / ε) ^ 2 *
          (((Finset.univ.image
            (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) :=
      le_trans hcardE
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hcard_nonneg hcard 2)
          (Nat.cast_nonneg _))
    exact ⟨le_trans h1
      (mul_le_mul_of_nonneg_left (himg_le hS)
        (sq_nonneg _)), hcard⟩
  · have hsum : (∑ p ∈ Finset.univ.image
          (fun a : E => (L.step a).q.1), logp p) ≤
        (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) *
          U := by
      have h := Finset.sum_le_sum (s := Finset.univ.image
        (fun a : E => (L.step a).q.1))
        (fun p hp => hcap p (hmem p hp).1)
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    exact le_trans hsum
      (mul_le_mul_of_nonneg_right (himg_le hS) hU)
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => hcap (L.step a).q.1 (hedges a).1)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => hcap a)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
