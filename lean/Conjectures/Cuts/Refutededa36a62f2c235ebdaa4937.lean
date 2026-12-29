import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.NoInd
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Dimension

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
## A separable stratifiable space with covering dimension at most one
## and large inductive dimension greater than one

Statement from The Formal Conjectures Authors, OpenProblemsInTopologyII,
Chapter15, problem_359_separable, revision 3bc39c3ca064. The original question
appears in G. Gruenhage, Open Problems in Topology II, chapter 15, 4(4).

Use pairs consisting of a time and a continuous real function on Baire space.
At most one evaluation can be irrational. Further evaluation constraints at
each time come from a transfinite selection in Coloring. Stratifiability
uses Yoshito Ishiki’s work on compact-open function spaces in Topology by
Example, TBE-OP-1844 (see the Ish files).

For any countable family of basic boxes, the endpoints can be varied so the
boundaries are disjoint. This gives the covering bound by finite grouping
and normal separation (Edges through Dimension).

Under the inductive bound, a frontier separating levels zero and one admits
a clopen separation according to a single evaluation. Approximate a crossing
of this frontier using rational step functions. Consecutive levels at which
the clopen decision changes yield two sequences converging to a common pair.
The space of rates of approximation allows a choice of a limiting time at
which this pair is permitted in the space (Crossing through NoInd).
-/

theorem Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937 : ¬ (by
  classical
  exact
    let dimLE := fun (X : Type) [TopologicalSpace X] (n : ℕ) => ∀ (𝓤 : Set (Set X)), 𝓤.Finite → (∀ U ∈ 𝓤, IsOpen U) → ⋃₀ 𝓤 = Set.univ → ∃ 𝓥 : Set (Set X), 𝓥.Finite ∧ (∀ V ∈ 𝓥, IsOpen V) ∧ ⋃₀ 𝓥 = Set.univ ∧
      (∀ V ∈ 𝓥, ∃ U ∈ 𝓤, V ⊆ U) ∧ ∀ x : X, {V ∈ 𝓥 | x ∈ V}.encard ≤ (n + 1 : ℕ)
    let indLT : ℕ → (X : Type) → [TopologicalSpace X] → Prop := fun n =>
      Nat.rec (motive := fun _ => (X : Type) → [TopologicalSpace X] → Prop)
        (fun X [TopologicalSpace X] => IsEmpty X)
        (fun _ prev X [TopologicalSpace X] => ∀ F U : Set X, IsClosed F → IsOpen U → F ⊆ U →
          ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U ∧ prev (frontier V)) n
    ∀ (X : Type) (_ : TopologicalSpace X), TopologicalSpace.SeparableSpace X → (T1Space X ∧ ∃ U : Set X → ℕ → Set X,
        (∀ H, IsClosed H → (∀ n, IsOpen (U H n)) ∧ Antitone (U H) ∧
          H = (⋂ n, U H n) ∧ H = (⋂ n, closure (U H n))) ∧
        ∀ H K, IsClosed H → IsClosed K → H ⊆ K → ∀ n, U H n ⊆ U K n) → ∀ n : ℕ,
          (dimLE X n ↔ indLT (n + 1) X)) := by
  intro h
  obtain ⟨D⟩ := SepDims359.Bernstein.coloring_exists
  exact D.not_ind ((h D.space inferInstance D.separable_space D.stratifiable 1).mp D.dim)
