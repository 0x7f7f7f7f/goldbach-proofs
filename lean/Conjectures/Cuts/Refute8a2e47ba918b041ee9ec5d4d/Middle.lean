import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Octet

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from nero-oss, sub_2851c817f28b1d2167001ed8166a90f7.
-- Rebased the imports to incorporate the family in the quantitative result.

/- Adapted from the proof by kent234535, Left to Solve PR 396532.
   https://github.com/lefttosolve2/open-math-agents/pull/396532
   Revision eb8d500bdd6cbdc9129d2c4b7875a22bc0e632b9.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Model declarations from google-deepmind/formal-conjectures,
   Copyright 2025 The Formal Conjectures Authors.
   Apache License 2.0. See LICENSE in the repository root.
   https://www.apache.org/licenses/LICENSE-2.0
   Changes for Goldbach by nero-oss: split modules, isolate the model,
   retain the integral scaling witness and use the frozen pair statement. -/

namespace Family22
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp8 : checkPoint 8 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp9 : checkPoint 9 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp10 : checkPoint 10 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp11 : checkPoint 11 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp12 : checkPoint 12 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp13 : checkPoint 13 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp14 : checkPoint 14 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp15 : checkPoint 15 := by decide +kernel

end Family22
