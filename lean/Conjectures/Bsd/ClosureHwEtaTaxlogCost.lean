import Mathlib
import Conjectures.Bsd.ClosureHwSpanRecipeFactor
import Conjectures.Bsd.ClosureHwCostUpperSource

/- Eta discretization and taxLog cost source audit.
The recipe integer field makes eta the reciprocal
of an even integer at least ten, taxLog is at
least log 200 and equals log (4 k N / ell), the
fee is one in the non-rank case and one over
4 k squared in the rank case, and the cost over
N bound is rewritten with the integer k in place
of eta.  No uniform cap on k is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwEtaTaxlogCost :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ (∀ j : I × Bool, Real.log 200 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d = Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / (L.slot j).ℓ)) ∧ (L.d.rank = false → L.d.N = 1 ∧ L.d.fee = 1) ∧ (L.d.rank = true → L.d.fee = 1 / (4 * (k : ℝ) ^ 2) ∧ L.d.fee ≤ 1 / 100) ∧ ∀ ε K B : ℝ, 0 < ε → 0 ≤ K → 0 ≤ B → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → (∀ j : I × Bool, (L.slot j).b ≤ B) → L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, -, -, -, -, hfee_false,
    hfee_true⟩ :=
    (Conjectures.Bsd.ClosureHwSpanRecipeFactor).2.1 L.d
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hN_one : (1 : ℝ) ≤ (L.d.N : ℝ) := by
    exact_mod_cast L.d.pos
  have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
  have harg : ∀ x : ℝ, x ≠ 0 →
      2 * (L.d.N : ℝ) / (L.d.η * x) =
        4 * (k : ℝ) * (L.d.N : ℝ) / x := by
    intro x hx
    rw [hketa]
    field_simp
    ring
  have htax : ∀ j : I × Bool,
      Real.log 200 ≤ (L.slot j).taxLog L.d ∧
        (L.slot j).taxLog L.d =
          Real.log (4 * (k : ℝ) * (L.d.N : ℝ) /
            (L.slot j).ℓ) := by
    intro j
    have hℓ := (L.slot j).pos
    have heq : (L.slot j).taxLog L.d =
        Real.log (4 * (k : ℝ) * (L.d.N : ℝ) /
          (L.slot j).ℓ) := by
      unfold Strip.taxLog
      rw [harg _ hℓ.ne']
    refine ⟨?_, heq⟩
    rw [heq]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hℓ]
    have h1 : (200 : ℝ) * (L.slot j).ℓ ≤ 20 := by
      have := (L.slot j).short
      linarith only [this]
    have h2 : (20 : ℝ) ≤ 4 * (k : ℝ) * (L.d.N : ℝ) := by
      have h := mul_le_mul hk5r hN_one (by norm_num)
        (by linarith only [hk5r])
      linarith only [h]
    linarith only [h1, h2]
  refine ⟨k, hk5, hketa, htax, hfee_false, fun hr => ?_,
    fun ε K B hε hK hB hge hcap hbcap => ?_⟩
  · obtain ⟨hfee, hle⟩ := hfee_true hr
    refine ⟨?_, hle⟩
    rw [hfee, hketa]
    field_simp
    ring
  · obtain ⟨-, -, -, -, hcost⟩ :=
      Conjectures.Bsd.ClosureHwCostUpperSource L hL
    obtain ⟨hbound, hcard⟩ :=
      hcost ε K B hε hK hB hge hcap hbcap
    rw [harg ε hε.ne'] at hbound
    exact ⟨hbound, hcard⟩
