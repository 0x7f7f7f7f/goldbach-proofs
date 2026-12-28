import Conjectures.Erdos.P1020.Layer7

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
def m24dT : Tree :=
    .r 14 (.r 10 (.r 8 (.m 48 (.m 36 (.r 7 (.m 30 (.m 27 .leaf .leaf) .leaf) (.m 30 .leaf
    .leaf)) (.r 7 .leaf .leaf)) (.m 98 (.r 7 (.m 73 .leaf .leaf) (.m 73 .leaf .leaf)) (.r 7 (.m
    198 .leaf .leaf) (.m 198 .leaf .leaf)))) (.m 48 (.m 36 (.m 30 (.r 9 .leaf .leaf) (.r 9 .leaf
    .leaf)) (.r 9 .leaf .leaf)) (.m 98 (.r 9 .leaf .leaf) (.r 9 (.m 198 .leaf .leaf) .leaf))))
    (.m 48 (.m 36 (.r 12 (.m 30 (.m 27 (.r 11 .leaf .leaf) .leaf) (.r 11 .leaf .leaf)) (.m 30
    .leaf .leaf)) (.r 12 (.r 11 .leaf .leaf) .leaf)) (.m 98 (.r 12 (.m 73 (.r 11 .leaf .leaf)
    (.r 11 .leaf .leaf)) (.m 73 .leaf .leaf)) (.r 12 (.m 198 (.r 11 .leaf .leaf) (.r 11 .leaf
    .leaf)) (.m 198 .leaf .leaf))))) (.m 48 (.r 19 (.m 36 (.r 17 (.m 30 (.m 27 .leaf .leaf)
    .leaf) .leaf) (.r 17 (.r 16 .leaf .leaf) .leaf)) (.m 36 (.m 30 .leaf .leaf) .leaf)) (.r 19
    (.m 98 (.r 17 (.m 73 (.r 16 .leaf .leaf) .leaf) .leaf) (.r 17 (.m 198 (.r 16 .leaf .leaf)
    (.r 16 .leaf .leaf)) .leaf)) (.m 98 (.m 73 .leaf .leaf) (.m 198 .leaf .leaf))))
theorem m24d : check many manyMore 8 m24dT ⟨24,0,7,23⟩ = true := by
  decide +kernel
def m7dT : Tree :=
    .r 14 (.r 10 (.r 8 (.r 7 .leaf .leaf) .leaf) .leaf) .leaf
theorem m7d : check few fewMore 8 m7dT ⟨7,7,7,23⟩ = true := by
  decide +kernel
def m6eT : Tree :=
    .r 48 .leaf .leaf
theorem m6e : check few fewMore 8 m6eT ⟨6,6,24,0⟩ = true := by
  decide +kernel
def m2cT : Tree :=
    .r 5 .leaf .leaf
theorem m2c : check few fewTwo 10 m2cT ⟨2,2,5,6⟩ = true := by
  decide +kernel
def m4aT : Tree :=
    .leaf
theorem m4a : check few fewMore 6 m4aT ⟨4,4,3,3⟩ = true := by
  decide +kernel
def m6bT : Tree :=
    .leaf
theorem m6b : check few fewMore 7 m6bT ⟨6,6,4,4⟩ = true := by
  decide +kernel
end Erdos1020.FixedLayer.Score.Box
end
