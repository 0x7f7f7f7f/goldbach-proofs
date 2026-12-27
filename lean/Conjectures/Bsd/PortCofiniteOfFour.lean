import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwCellshortDivert
import Conjectures.Bsd.ClosureHwCelllongDivert

open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.PortCofiniteOfFour : (by
  classical
  exact (∀ e : Conjectures.Bsd.SeedEc.Env, e.Untwisted → ∀ c : ℝ, 0 < c →
      c < (e.r : ℝ) → ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ e.flip false P X (X^27) (X^24 / 2) c 1) →
    (∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ e.flip true P X (X^27) (X^10 / 2) 0 1) →
    (∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (P.n : ℝ) ≤ Real.exp (2*X) →
      ∀ χ : Conjectures.Bsd.SeedTests.Window.Color,
      (χ = Conjectures.Bsd.SeedTests.Window.clear ∨ χ = e.flip) →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ χ true P X X (X^10 / 2) 0 1) →
    (∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (P.n : ℝ) ≤ Real.exp (2*X) →
      ∀ χ : Conjectures.Bsd.SeedTests.Window.Color,
      (χ = Conjectures.Bsd.SeedTests.Window.clear ∨ χ = e.flip) →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ χ true P X X (X^10 / 2) 0 (-1)) →
    ∀ e : Conjectures.Bsd.SeedEc.Env, ∀ (S : Set Nat.Primes),
      (∀ p ∈ S, p ∉ e.bad) → Sᶜ.Finite → ∀ r : ℕ,
      (r = 0 ∨ r = e.r ∧ e.Untwisted) →
      Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r) := by
  intro debit spin plus minus e S good hfin r hr
  have hs : S ⊆ (e.bad : Set Nat.Primes)ᶜ := fun p hp => good p hp
  have hf : ((e.bad : Set Nat.Primes)ᶜ \ S).Finite := hfin.subset (fun _ h => h.2)
  have short (χ : Color) (hχ : χ = clear ∨ χ = e.flip) : CellShort S e.θ χ := by
    apply Conjectures.Bsd.ClosureHwCellshortDivert _ _ _ _ hs hf
    filter_upwards [plus e, minus e] with X h₁ h₂
    intro P hp hn ζ hζ
    rcases hζ with rfl | rfl
    · exact h₁ P hp hn χ hχ
    · exact h₂ P hp hn χ hχ
  refine ⟨short clear (.inl rfl), short e.flip (.inr rfl), ?_⟩
  apply Conjectures.Bsd.ClosureHwCelllongDivert _ _ _ _ _ hs hf
  intro c hc
  by_cases hpos : 0 < c
  · obtain ⟨he, hu⟩ : r = e.r ∧ e.Untwisted := hr.resolve_left (by
      intro hr0
      rw [hr0, Nat.cast_zero] at hc
      exact (not_lt_of_ge hpos.le) hc)
    rw [he] at hc
    refine ⟨c, le_rfl, 24, by decide, ?_⟩
    filter_upwards [spin e, debit e hu c hpos hc] with X h₁ h₂
    exact fun P hp hq hn => ⟨h₁ P hp hq hn, h₂ P hp hq hn⟩
  · refine ⟨0, le_of_not_gt hpos, 24, by decide, ?_⟩
    filter_upwards [spin e, Filter.eventually_ge_atTop (1 : ℝ)] with X h₁ hx
    intro P hp hq hn
    have hh := h₁ P hp hq hn
    refine ⟨hh, ?_⟩
    obtain ⟨T, δ, hd, h⟩ := hh
    refine ⟨T, δ, hd, ?_⟩
    intro p hmem ht k hk ha
    obtain ⟨R, hR⟩ := h p hmem ht k hk ha
    refine ⟨R, ?_⟩
    intro n s x m σ hmem' hsep hm t a
    have hD : X^10 / 2 ≤ X^24 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hx (by decide : 10 ≤ 24)) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hD (Finset.sum_nonneg (s := s) (fun i _ => sq_nonneg (m i)))
    simpa only [mark, not_true_eq_false, ne_eq, and_false, and_self, if_false, Bool.false_eq_true, false_and]
      using (hR n s x m (fun _ => false) hmem' hsep hm t a).trans hmul
