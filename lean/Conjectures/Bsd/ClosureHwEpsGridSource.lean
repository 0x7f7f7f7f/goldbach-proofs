import Mathlib
import Conjectures.Bsd.ClosureHwEpsFloorSource
import Conjectures.Bsd.ClosureHwCoverPosSource

/- Eps grid and finite type source audit.  False
ell on a grid with denominator D gives the uniform
floor 1/D, and false ell ranging in a finite set of
positive reals gives its minimum as a floor.  With
a nontrivial slot and an image bound the assembly
then depends on D instead of an abstract eps.
No grid or finite type structure is proved for
real layouts and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwEpsGridSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ D : ℝ, 0 < D → (∀ i : I, ∃ n : ℕ, 1 ≤ n ∧ (L.slot (i, false)).ℓ = (n : ℝ) / D) → (∀ i : I, 1 / D ≤ (L.slot (i, false)).ℓ) ∧ (Nonempty I → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * D)) ∧ (∀ T : Finset ℝ, (∀ x ∈ T, 0 < x) → Nonempty I → (∀ i : I, (L.slot (i, false)).ℓ ∈ T) → ∃ ε : ℝ, 0 < ε ∧ ε ∈ T ∧ (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) ∧ ε ≤ 1 / 10 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ∧ ∀ D M : ℝ, 0 < D → (∀ i : I, ∃ n : ℕ, 1 ≤ n ∧ (L.slot (i, false)).ℓ = (n : ℝ) / D) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ M → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * D) ^ 2 * M * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * (1 / D) * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * D) * (Real.sqrt (L.cost / ((L.d.N : ℝ) * (1 / D) * Real.log 200))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * D) := by
  intro I E _ _ S L hL
  classical
  have hgrid_floor : ∀ D : ℝ, 0 < D →
      (∀ i : I, ∃ n : ℕ, 1 ≤ n ∧
        (L.slot (i, false)).ℓ = (n : ℝ) / D) →
      ∀ i : I, 1 / D ≤ (L.slot (i, false)).ℓ := by
    intro D hD hgrid i
    obtain ⟨n, hn, hℓ⟩ := hgrid i
    rw [hℓ]
    gcongr
    exact_mod_cast hn
  refine ⟨fun D hD hgrid => ⟨hgrid_floor D hD hgrid,
      fun hI => ?_⟩, fun T hT hI hmem => ?_,
    fun D M hD hgrid hslot hM => ?_⟩
  · have hceil :=
      (Conjectures.Bsd.ClosureHwEpsFloorSource L hL).2.1
        hI (1 / D) (by positivity) (hgrid_floor D hD hgrid)
    have h := hceil.2.1
    have heq : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (1 / D) ≤ 2 * logp L.ret.p := h
    have h2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
        2 * logp L.ret.p * D := by
      have h3 := mul_le_mul_of_nonneg_right heq hD.le
      rw [mul_assoc, one_div, inv_mul_cancel₀ hD.ne',
        mul_one] at h3
      linarith only [h3]
    exact h2
  · obtain ⟨i0⟩ := hI
    obtain ⟨ε, hεmem, hmin⟩ :=
      Finset.exists_min_image T id
        ⟨(L.slot (i0, false)).ℓ, hmem i0⟩
    have hε : 0 < ε := hT ε hεmem
    have hge : ∀ i : I, ε ≤ (L.slot (i, false)).ℓ := by
      intro i
      have h := hmin (L.slot (i, false)).ℓ (hmem i)
      simpa using h
    have hceil :=
      (Conjectures.Bsd.ClosureHwEpsFloorSource L hL).2.1
        ⟨i0⟩ ε hε hge
    have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
        (2 * logp L.ret.p) / ε :=
      (le_div_iff₀ hε).mpr hceil.2.1
    exact ⟨ε, hε, hεmem, hge, hceil.1, hcard⟩
  · have hε : (0 : ℝ) < 1 / D := by positivity
    obtain ⟨hRb, hW, -, hcard⟩ :=
      (Conjectures.Bsd.ClosureHwCoverPosSource L hL).2.2.2.2
        (1 / D) M hε (hgrid_floor D hD hgrid) hslot hM
    have heq : (2 * logp L.ret.p) / (1 / D) =
        2 * logp L.ret.p * D := by
      field_simp
    rw [heq] at hRb hW hcard
    exact ⟨hRb, hW, hcard⟩
