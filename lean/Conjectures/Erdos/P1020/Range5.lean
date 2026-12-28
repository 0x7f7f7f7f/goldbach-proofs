import Conjectures.Erdos.P1020.Layer7

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
def m2eT : Tree :=
    .r 48 (.r 36 (.r 30 (.r 27 (.r 25 .leaf .leaf) .leaf) (.r 33 .leaf .leaf)) (.r 42 .leaf
    .leaf)) (.r 98 (.r 73 (.r 61 .leaf .leaf) .leaf) (.r 198 (.r 148 .leaf .leaf) (.r 398 .leaf
    .leaf)))
theorem m2e : check few fewTwo 10 m2eT ⟨2,2,24,0⟩ = true := by
  decide +kernel
def m2dT : Tree :=
    .r 14 (.r 10 (.r 8 (.r 7 .leaf .leaf) (.r 9 .leaf .leaf)) (.r 12 (.r 11 .leaf .leaf) (.r 13
    .leaf .leaf))) (.r 19 (.r 17 (.r 16 (.r 15 .leaf .leaf) .leaf) .leaf) (.r 21 .leaf .leaf))
theorem m2d : check few fewTwo 10 m2dT ⟨2,2,7,23⟩ = true := by
  decide +kernel
def m8aT : Tree :=
    .m 15 (.m 11 (.m 9 (.m 8 .leaf .leaf) (.m 10 .leaf .leaf)) (.m 13 .leaf .leaf)) (.m 19 .leaf
    .leaf)
theorem m8a : check many manyMore 6 m8aT ⟨8,23,3,3⟩ = true := by
  decide +kernel
def m3eT : Tree :=
    .r 48 (.r 36 .leaf .leaf) (.r 98 (.r 73 .leaf .leaf) (.r 198 .leaf (.r 398 .leaf .leaf)))
theorem m3e : check few fewMore 10 m3eT ⟨3,3,24,0⟩ = true := by
  decide +kernel
def m24aT : Tree :=
    .m 48 (.m 36 (.m 30 .leaf .leaf) .leaf) (.m 98 .leaf .leaf)
theorem m24a : check many manyMore 6 m24aT ⟨24,0,3,3⟩ = true := by
  decide +kernel
def m6dT : Tree :=
    .r 14 (.r 10 (.r 8 .leaf .leaf) .leaf) .leaf
theorem m6d : check few fewMore 8 m6dT ⟨6,6,7,23⟩ = true := by
  decide +kernel
def m4cT : Tree :=
    .r 5 .leaf .leaf
theorem m4c : check few fewMore 10 m4cT ⟨4,4,5,6⟩ = true := by
  decide +kernel
def m3aT : Tree :=
    .leaf
theorem m3a : check few fewMore 6 m3aT ⟨3,3,3,3⟩ = true := by
  decide +kernel
def m4bT : Tree :=
    .leaf
theorem m4b : check few fewMore 7 m4bT ⟨4,4,4,4⟩ = true := by
  decide +kernel
def m7aT : Tree :=
    .leaf
theorem m7a : check few fewMore 6 m7aT ⟨7,7,3,3⟩ = true := by
  decide +kernel
end Erdos1020.FixedLayer.Score.Box
end
