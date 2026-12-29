import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Conclusion

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
## An M₁ space of covering dimension zero with no M₀ basis

Statement adapted from The Formal Conjectures Authors,
OpenProblemsInTopologyII/Chapter15.lean, problem_356, revision 3bc39c3ca064.
The original problem appears in G. Gruenhage, Open Problems in Topology II,
chapter 15, problem 4(1).

Take a subspace of the real compact-open function space over Baire space.
On each compact set we reserve a dense set of common omitted values. This
provides clopen neighborhoods, and the countable network gives the required
finite disjoint refinements. The hereditary M₁ theorem is adapted from
Yoshito Ishiki, Topology by Example, TBE-OP-1844 (see the Ish files).

The point-value restrictions also allow selections against all countable
families of continuous readings on Polish parameter spaces whose projection
is too large to be covered by countably many compacta. The main construction
is in Palette, using the binary splitting argument and transfinite recursion.

To rule out an M₀ basis, record the ordered pairs of rational steps separated
by each layer. At a suitable branch, loss of membership cannot persist along
an infinite chain of updates. At a terminal step the record determines all
subsequent decisions. Two rational sequences with opposite decisions converge
to a common permitted limit, contradicting clopenness.
-/

theorem Conjectures.Cuts.Refute1f6f90d601892aed13b38f85 : ¬ (by
  classical
  exact
    let dimLE := fun (X : Type) [TopologicalSpace X] (n : ℕ) => ∀ (𝓤 : Set (Set X)), 𝓤.Finite → (∀ U ∈ 𝓤, IsOpen U) → ⋃₀ 𝓤 = Set.univ → ∃ 𝓥 : Set (Set X), 𝓥.Finite ∧ (∀ V ∈ 𝓥, IsOpen V) ∧ ⋃₀ 𝓥 = Set.univ ∧
      (∀ V ∈ 𝓥, ∃ U ∈ 𝓤, V ⊆ U) ∧ ∀ x : X, {V ∈ 𝓥 | x ∈ V}.encard ≤ (n + 1 : ℕ)
    ∀ (X : Type) (_ : TopologicalSpace X), dimLE X 0 →
          (T3Space X ∧ (∃ B : ℕ → Set (Set X), TopologicalSpace.IsTopologicalBasis (⋃ n, B n) ∧
        (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
        ∀ n, ∀ U ∈ B n, True)) → (T3Space X ∧ (∃ B : ℕ → Set (Set X), TopologicalSpace.IsTopologicalBasis (⋃ n, B n) ∧
        (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
        ∀ n, ∀ U ∈ B n, IsClopen U))) := by
  intro h
  obtain ⟨X,t,d,m,n⟩ := M0356.counterexample
  exact n (h X t d m).2