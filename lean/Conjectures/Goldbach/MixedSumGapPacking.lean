import Mathlib
import Conjectures.Goldbach.MixedSumGapPacking.RainbowArithmetic

theorem Conjectures.Goldbach.MixedSumGapPacking : (by
  classical
  exact ∀ (V E R : Type) [Finite V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (edges : Finset E) (l r : E → V) (s : V → Bool) (b : V → R) (A : V → Finset R),
    let y := fun i x => if s i then b i - x else x + b i
    let P := fun i x => ({x, y i x} : Finset R)
    let d := ∑ e ∈ edges, (Finsupp.single (l e) 1 + Finsupp.single (r e) 1 : V →₀ ℕ)
    (∀ e ∈ edges, l e ≠ r e) →
    (∀ i, ∀ x ∈ A i, x < y i x) →
    (∀ i, (if s i then d i else 2 * d i) < (A i).card) →
    ∃ x : V → R, (∀ i, x i ∈ A i) ∧
      ∀ e ∈ edges, Disjoint (P (l e) (x (l e))) (P (r e) (x (r e)))) := by
  classical
  intro V E R _ _ _ _ edges l r s b A y P d he h hs
  exact MixedSumGapPackingRainbowPairs.mixed_graph edges l r he s b A h hs
