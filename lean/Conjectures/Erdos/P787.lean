import Conjectures.Erdos.P787.Frequencies
import Conjectures.Erdos.P787.Densities
import Conjectures.Erdos.P787.Transfer
import Conjectures.Erdos.P787.Regions

/- SPDX-License-Identifier: Apache-2.0
Sum-avoiding subsets of real numbers. Proof of the requested eventual log-power bound.
Mathematical argument by Samuel Korsky, Sum-Avoiding Subsets and a Problem of
Erdős and Moser, Hexagon Math 2612.09193v1, 2026-12-27.
https://hexagonmath.org/abs/2612.09193v1
Formalization and adaptation by @NianSi-AI with Codex on toolchain 4.36.0.
We use a finite random projection, a fixed-depth induction, and explicit
bounds for mixtures and spectral smoothing. We only assert the exponent
requested here. The stronger asymptotic estimate is not needed.
The integer-model and analysis helpers adapt the Left to Solve project
under the Apache License, version 2.0. The positive-integer reduction uses
the Beker formalization by @aliuyar1234 and the integer model by @Genbox.
https://github.com/lefttosolve2/open-math-agents/pull/76
https://github.com/lefttosolve2/open-math-agents/pull/67851
https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/proofs/Erdos787.erdos_787.variants.beker.lean
Selection, imports, proof details and individual statements were changed.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
License and notice are also available at
https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/LICENSE
https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/NOTICE
The project LICENSE contains the same Apache 2.0 text.
-/

theorem Conjectures.Erdos.P787 : ((
letI := Classical.propDecidable;
let g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B : Finset ℝ, B ⊆ A ∧ m ≤ B.card ∧
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ + b₂ ∉ A};
∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ^ 100 ≤ (g n : ℝ)
)) := by
  exact AV787.finish AV787.project
    (AV787.ordered
      (AV787.assemble AV787.splitter AV787.stabilizer (AV787.build_frames AV787.balls AV787.scales)))
