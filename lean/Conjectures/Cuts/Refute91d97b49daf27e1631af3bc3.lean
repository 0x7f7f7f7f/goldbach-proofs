import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Encode
import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Limit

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
## A perfect surjection from a μ-space onto a space outside that class

Statement adapted from The Formal Conjectures Authors,
OpenProblemsInTopologyII/Chapter15.lean, problem_355.
The question is Problem 3 in Gruenhage, Open Problems in Topology II,
chapter 15.

Each point of the image consists of a real parameter and a continuous
real function on Cantor space with the pointwise topology. At each
parameter we forbid all heights specified by its comparison sequences.
Retaining one such sequence gives the source of a proper surjection.
Continuous binary tests give the source embedding in Encode.

Network uses part of Yoshito Ishiki's work on countable tests,
Topology by Example, TBE-OP-1844, CompactOpenFunctions. For the argument
here, the countable layers from a proposed image embedding would miss
the limiting function produced by Chain and Limit. The key step Avoid
uses two distinct heights and the intermediate value property to
avoid each successive forbidden graph without losing the gap between
the two endpoint readings.
-/

theorem Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3 : ¬ (by
  classical
  exact
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y), T2Space Y →
          (∃ (Z : ℕ → Type) (_ : ∀ n, TopologicalSpace (Z n)),
        (∀ n, T2Space (Z n) ∧ ParacompactSpace (Z n) ∧
          ∃ F : ℕ → Set (Z n), (⋃ k, F k) = Set.univ ∧ ∀ k, IsClosed (F k) ∧ TopologicalSpace.MetrizableSpace (F k)) ∧
        ∃ f : X → ∀ n, Z n, Topology.IsEmbedding f) → ∀ f : X → Y, IsProperMap f → f.Surjective → (∃ (Z : ℕ → Type) (_ : ∀ n, TopologicalSpace (Z n)),
        (∀ n, T2Space (Z n) ∧ ParacompactSpace (Z n) ∧
          ∃ F : ℕ → Set (Z n), (⋃ k, F k) = Set.univ ∧ ∀ k, IsClosed (F k) ∧ TopologicalSpace.MetrizableSpace (F k)) ∧
        ∃ f : Y → ∀ n, Z n, Topology.IsEmbedding f)) := by
  intro h
  exact SplitGraph.not_mu (h SplitGraph.X SplitGraph.Y _ _ inferInstance
    SplitGraph.source_mu SplitGraph.proj SplitGraph.proj_proper SplitGraph.proj_onto)
