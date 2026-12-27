import Mathlib
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part01
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part02
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part03
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part04
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part05
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part06
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part07
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part08

open GoldbachResearch.Dy03LowSieve Filter

theorem Conjectures.TriangleLogSaving.Dy03LowSieve : (by
  classical
  exact
    ∀ C : ℝ, 0 < C →
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    let X : ℕ := 2^k
    let L := Real.log (X : ℝ)
    let I := Finset.Icc (3*X/8) (5*X/8)
    let D : ℕ := ⌊(X : ℝ)^θ⌋₊
    let y : ℕ := ⌊Real.exp (C * (Real.log L)^2)⌋₊
    let J := I.filter fun m => y < m.minFac ∧ y < (X-m).minFac
    let U := J.filter fun m => Nat.Prime (X-m)
    let V := J.filter fun m => ∀ d ∈ Finset.Icc 1 D, ∃ n ∈ U, n % d = m % d
    let W := V.filter fun m => ¬ Nat.Prime m
    ∀ u : ℕ → ℕ → ℝ,
    let f := fun m : ℕ => ∑ d ∈ Finset.Icc 1 D, u d (m % d)
    2*(∑ m ∈ U, f m) ≤ ∑ m ∈ W, max (f m) 0) := by
  intro C hC
  exact fixed_lower_sieve hC
