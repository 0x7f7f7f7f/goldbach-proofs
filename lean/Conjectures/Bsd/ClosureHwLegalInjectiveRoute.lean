import Mathlib
import Conjectures.Bsd.ClosureHwRbDCoverJoint
import Conjectures.Bsd.ClosureHwEllMomentRatio
import Conjectures.Bsd.ClosureHwStepCountInjective

/- Legal field audit.  The injective field is
injectivity of the step map, not of the
endpoint pair map; route gives low != high
and equality of q from the prime plus one
endpoint.  Hence the triple (low, high, q.1)
is injective and the step count is at most
slot count squared times the step prime image
cardinality.  Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwLegalInjectiveRoute :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ a : E, (L.step a).low ≠ (L.step a).high) ∧ (∀ a : E, (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p) ∧ (∀ a b : E, (L.step a).q.1 = (L.step b).q.1 → (L.step a).low = (L.step b).low ∨ (L.step a).high = (L.step b).high → (L.step a).q = (L.step b).q) ∧ (∀ a b : E, (L.step a).low = (L.step b).low → (L.step a).high = (L.step b).high → (L.step a).q.1 = (L.step b).q.1 → a = b) ∧ Function.Injective (fun a : E => ((L.step a).low, (L.step a).high, (L.step a).q.1)) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 * (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ∧ ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K)) := by
  intro I E _ _ S L hL
  classical
  have hkey : ∀ a b : E, (L.step a).low = (L.step b).low →
      (L.step a).high = (L.step b).high →
      (L.step a).q.1 = (L.step b).q.1 → a = b := by
    intro a b hlo hhi hq
    have hqeq : (L.step a).q = (L.step b).q :=
      (hL.route a b hq).2 (Or.inl hlo)
    apply hL.injective
    show (⟨(L.step a).q, (L.step a).low, (L.step a).high⟩ :
        Step (I × Bool)) =
      ⟨(L.step b).q, (L.step b).low, (L.step b).high⟩
    rw [hqeq, hlo, hhi]
  have htriple : Function.Injective
      (fun a : E => ((L.step a).low, (L.step a).high,
        (L.step a).q.1)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact hkey a b h.1 h.2.1 h.2.2
  have hcardE : ((Finset.univ : Finset E).card : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 *
        (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) := by
    have hf : Function.Injective
        (fun a : E => ((L.step a).low, (L.step a).high,
          (⟨(L.step a).q.1, Finset.mem_image.mpr
            ⟨a, Finset.mem_univ a, rfl⟩⟩ :
            {x // x ∈ Finset.univ.image
              (fun a : E => (L.step a).q.1)}))) := by
      intro a b h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact hkey a b h.1 h.2.1 h.2.2
    have h := Fintype.card_le_of_injective _ hf
    simp only [Fintype.card_prod, Fintype.card_coe] at h
    rw [← Fintype.card_prod I Bool] at h
    rw [Finset.card_univ, Finset.card_univ]
    have h2 : (Fintype.card E : ℝ) ≤
        (Fintype.card (I × Bool) : ℝ) *
          ((Fintype.card (I × Bool) : ℝ) *
            ((Finset.univ.image
              (fun a : E => (L.step a).q.1)).card : ℝ)) := by
      exact_mod_cast h
    nlinarith only [h2]
  refine ⟨fun a => (hL.route a a rfl).1, fun a => hL.edges a,
    fun a b h1 h2 => (hL.route a b h1).2 h2, hkey, htriple,
    hcardE, fun K ε hK hcap hε hge hcover => ?_⟩
  obtain ⟨-, hcardε, hsumℓ, -, -, -, -, -, -, -, -, -, -, -,
    -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
  have hcardε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
      ε ≤ 2 * logp L.ret.p := le_trans hcardε hsumℓ
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    (le_div_iff₀ hε).mpr hcardε2
  have hcard_nonneg :
      (0 : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
    Nat.cast_nonneg _
  have himg_nonneg : (0 : ℝ) ≤
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hcardE2 : ((Finset.univ : Finset E).card : ℝ) ≤
      ((2 * logp L.ret.p) / ε) ^ 2 *
        (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) :=
    le_trans hcardE (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hcard_nonneg hcard 2) himg_nonneg)
  have heta_sq : L.d.η ^ 2 ≤ 1 / 100 := by
    nlinarith only [L.d.jitter, L.d.small]
  have hΩ : (0 : ℝ) ≤ 2 * Real.exp (-1) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  obtain ⟨-, -, -, -, hKrb⟩ :=
    Conjectures.Bsd.ClosureHwRbDCoverJoint L hL
      (2 * Real.exp (-1)) (1 / 100) hΩ
      (fun a => ClosureHwStepCountInjectiveAux.weight_le
        (L.step a).q) heta_sq
  have hcoef : (3 : ℝ) + 2 * (1 / 100) / 3 = 451 / 150 := by
    norm_num
  rw [hcoef] at hKrb
  have hRb_ratio := hKrb K hK hcap hcover
  have hcoef_nonneg : (0 : ℝ) ≤
      (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (by norm_num))
      (mul_nonneg (Real.sqrt_nonneg 2) hK)
  have hRb : (∑ a, weight (L.step a).q *
        min (L.slot (L.step a).low).ℓ
          (L.slot (L.step a).high).ℓ *
        (((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m))) /
        Real.sqrt L.cover ≤
      ((2 * logp L.ret.p) / ε) ^ 2 *
        (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) *
        (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 * K) := by
    refine hRb_ratio.trans ?_
    have h := mul_le_mul_of_nonneg_right hcardE2 hcoef_nonneg
    have heq1 : ((Finset.univ : Finset E).card : ℝ) *
          (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K) =
        ((Finset.univ : Finset E).card : ℝ) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K)) := by ring
    have heq2 : ((2 * logp L.ret.p) / ε) ^ 2 *
          (((Finset.univ.image
            (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) *
          (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K) =
        (((2 * logp L.ret.p) / ε) ^ 2 *
          (((Finset.univ.image
            (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ)) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K)) := by ring
    linarith only [h, heq1, heq2]
  exact ⟨hcard, hcardE2, hRb⟩
