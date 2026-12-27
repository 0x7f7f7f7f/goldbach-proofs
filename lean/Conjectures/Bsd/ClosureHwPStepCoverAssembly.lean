import Mathlib
import Conjectures.Bsd.ClosureHwRetInSAssembly
import Conjectures.Bsd.ClosureHwQNscaleCap

/- P step cover assembly.  Step cover gives
finiteness of S, an explicit prime cap from the
return and step prime values, and the assembly
with the step count in place of |S| - 1.  The
step cover structure in real layouts is not
proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwPStepCoverAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∀ ε C : ℝ, 0 < ε → 0 ≤ C → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → L.cost ≤ C * (L.d.N : ℝ) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (C / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (ε * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((Finset.univ : Finset E).card : ℝ)) := by
  intro I E _ _ S L hL hcover
  classical
  have hsub : S ⊆ ↑(insert L.ret.p
      (Finset.univ.image (fun a : E => (L.step a).q.1))) := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_insert_iff,
      Set.mem_range]
    rcases hcover p hp with h | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, h.symm⟩
  have hfin : S.Finite :=
    Set.Finite.subset (Finset.finite_toSet _) hsub
  have hncard : (S.ncard : ℝ) ≤
      ((Finset.univ : Finset E).card : ℝ) + 1 := by
    have h1 : S.ncard ≤ (insert L.ret.p
        (Finset.univ.image
          (fun a : E => (L.step a).q.1))).card := by
      have h := Set.ncard_le_ncard hsub
        (Finset.finite_toSet _)
      rwa [Set.ncard_coe_finset] at h
    have h2 := Finset.card_insert_le L.ret.p
      (Finset.univ.image (fun a : E => (L.step a).q.1))
    have h3 := Finset.card_image_le
      (s := (Finset.univ : Finset E))
      (f := fun a : E => (L.step a).q.1)
    have h4 : S.ncard ≤ (Finset.univ : Finset E).card + 1 := by
      omega
    have h5 : ((S.ncard : ℕ) : ℝ) ≤
        (((Finset.univ : Finset E).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast h4
    push_cast at h5
    exact h5
  obtain ⟨hret, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwRetInSAssembly L hL
  set P : ℝ := (L.ret.p.val : ℝ) +
    (∑ a, ((L.step a).q.1.val : ℝ)) + 2 with hPdef
  have hsum_nonneg : (0 : ℝ) ≤
      ∑ a, ((L.step a).q.1.val : ℝ) :=
    Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
  have hcap : ∀ p ∈ S, (p.val : ℝ) ≤ P := by
    intro p hp
    rcases hcover p hp with rfl | ⟨a, rfl⟩
    · rw [hPdef]
      have h1 : (0 : ℝ) ≤ (L.ret.p.val : ℝ) :=
        Nat.cast_nonneg _
      linarith only [hsum_nonneg, h1]
    · have hsingle : ((L.step a).q.1.val : ℝ) ≤
          ∑ a, ((L.step a).q.1.val : ℝ) :=
        Finset.single_le_sum
          (f := fun a : E => ((L.step a).q.1.val : ℝ))
          (fun a _ => Nat.cast_nonneg _)
          (Finset.mem_univ a)
      rw [hPdef]
      have h1 : (0 : ℝ) ≤ (L.ret.p.val : ℝ) :=
        Nat.cast_nonneg _
      linarith only [hsingle, h1]
  refine ⟨P, by
    rw [hPdef]
    have h1 : (0 : ℝ) ≤ (L.ret.p.val : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hsum_nonneg, h1], rfl,
    hcap L.ret.p hret, hcap, hfin, hncard,
    fun ε C hε hC hall hfalse hslot hcost => ?_⟩
  obtain ⟨hRb, hW, hcard, hcarde⟩ :=
    hfun ε C P hε hfalse hslot hfin hcost
      (hcap L.ret.p hret)
  obtain ⟨-, -, -, -, hQ, -, -⟩ :=
    Conjectures.Bsd.ClosureHwQNscaleCap L hL ε C hε
      hall hcost
  have hA : (0 : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 :=
    sq_nonneg _
  have hlog200 : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  have hOM : (0 : ℝ) ≤ 2 * Real.exp (-1) := by
    have h := Real.exp_pos (-1 : ℝ)
    linarith only [h]
  have hX : (0 : ℝ) ≤ Real.sqrt 2 *
      Real.sqrt (C / (ε * Real.log 200)) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have hSle : (S.ncard : ℝ) - 1 ≤
      ((Finset.univ : Finset E).card : ℝ) := by
    linarith only [hncard]
  have hstep1 := mul_le_mul_of_nonneg_left hSle hA
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 hOM
  have hstep3 := mul_le_mul_of_nonneg_right hstep2
    (show (0 : ℝ) ≤ 451 / 150 by norm_num)
  have hstep4 := mul_le_mul_of_nonneg_right hstep3 hX
  have hRb2 := le_trans hRb hstep4
  have hcarde2 := le_trans hcarde
    (mul_le_mul_of_nonneg_left hSle hA)
  exact ⟨hRb2, hW, hQ, hcard, hcarde2⟩
