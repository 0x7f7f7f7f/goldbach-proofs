import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.IshStratification
import Mathlib.Analysis.Real.Cardinality

/-
SPDX-License-Identifier: Apache-2.0
Dimension and point-set conventions.
-/

namespace SepDims359
open Set

abbrev Pt := ℕ → ℕ
abbrev MapR := C(Pt,ℝ)

/-- Small sets in Baire space may be covered by countably many compacta. -/
def Thin (A : Set Pt) : Prop :=
  ∃ K : ℕ → Set Pt, (∀ n, IsCompact (K n)) ∧ A ⊆ ⋃ n, K n

def DimBound (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (𝓤 : Set (Set X)), 𝓤.Finite → (∀ U ∈ 𝓤, IsOpen U) → ⋃₀ 𝓤 = univ →
    ∃ 𝓥 : Set (Set X), 𝓥.Finite ∧ (∀ V ∈ 𝓥, IsOpen V) ∧ ⋃₀ 𝓥 = univ ∧
      (∀ V ∈ 𝓥, ∃ U ∈ 𝓤, V ⊆ U) ∧ ∀ x : X, {V ∈ 𝓥 | x ∈ V}.encard ≤ (n + 1 : ℕ)

/-- A vertical coordinate at which certain points require rational readings. -/
structure Coloring where
  K : ℝ → Set Pt
  thin : ∀ t, Thin (K t)
  rich : ∀ S : Set Pt, Thin S →
    ∃ T : ℕ → Set ℝ, (∀ i, ∀ a b : ℝ, a < b → ∃ t ∈ T i, t ∈ Ioo a b) ∧
      (∀ i, ∀ t ∈ T i, S ⊆ K t ∧ ∀ q : ℚ, (q : ℝ) ≠ t) ∧
      ∀ i j, ∀ t ∈ T i, t ∈ T j → i = j
  spare : ∀ f : C(Pt,ℝ), Cardinal.mk (range f) = Cardinal.continuum →
    ∃ x, K (f x) = ∅

def RationalAt (f : MapR) (y : Pt) := ∃ q : ℚ, (q : ℝ) = f y

def Coloring.space (D : Coloring) : Set (ℝ × MapR) :=
  {z | {y | ¬ RationalAt z.2 y}.Subsingleton ∧ ∀ y ∈ D.K z.1, RationalAt z.2 y}

end SepDims359
