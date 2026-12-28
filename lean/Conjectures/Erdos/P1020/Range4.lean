import Conjectures.Erdos.P1020.Layer7

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
def m8eT : Tree :=
    .m 15 (.m 11 (.r 48 (.m 9 (.r 36 (.r 30 .leaf .leaf) .leaf) (.r 36 (.r 30 .leaf .leaf)
    .leaf)) (.m 9 (.r 98 .leaf .leaf) (.r 98 .leaf .leaf))) (.r 48 (.r 36 (.m 13 (.r 30 .leaf
    .leaf) .leaf) .leaf) (.r 98 (.m 13 .leaf .leaf) (.m 13 .leaf .leaf)))) (.r 48 (.r 36 (.m 19
    (.r 30 .leaf .leaf) (.r 30 .leaf .leaf)) (.m 19 .leaf .leaf)) (.r 98 (.m 19 .leaf .leaf) (.m
    19 (.r 198 .leaf .leaf) (.r 198 .leaf (.m 21 .leaf .leaf)))))
theorem m8e : check many manyMore 8 m8eT ⟨8,23,24,0⟩ = true := by
  decide +kernel
def m8cT : Tree :=
    .m 15 (.m 11 (.m 9 (.r 5 .leaf .leaf) (.r 5 .leaf .leaf)) (.r 5 .leaf .leaf)) (.r 5 (.m 19
    .leaf .leaf) .leaf)
theorem m8c : check many manyMore 7 m8cT ⟨8,23,5,6⟩ = true := by
  decide +kernel
def m8bT : Tree :=
    .m 15 (.m 11 (.m 9 (.m 8 .leaf .leaf) (.m 10 .leaf .leaf)) (.m 13 .leaf .leaf)) (.m 19 .leaf
    .leaf)
theorem m8b : check many manyMore 7 m8bT ⟨8,23,4,4⟩ = true := by
  decide +kernel
def m24cT : Tree :=
    .m 48 (.r 5 (.m 36 .leaf .leaf) .leaf) (.r 5 (.m 98 .leaf .leaf) .leaf)
theorem m24c : check many manyMore 7 m24cT ⟨24,0,5,6⟩ = true := by
  decide +kernel
def m4dT : Tree :=
    .r 14 (.r 10 (.r 8 .leaf .leaf) .leaf) .leaf
theorem m4d : check few fewMore 10 m4dT ⟨4,4,7,23⟩ = true := by
  decide +kernel
def m7eT : Tree :=
    .r 48 .leaf .leaf
theorem m7e : check few fewMore 8 m7eT ⟨7,7,24,0⟩ = true := by
  decide +kernel
def m6cT : Tree :=
    .r 5 .leaf .leaf
theorem m6c : check few fewMore 7 m6cT ⟨6,6,5,6⟩ = true := by
  decide +kernel
def m5aT : Tree :=
    .leaf
theorem m5a : check few fewMore 6 m5aT ⟨5,5,3,3⟩ = true := by
  decide +kernel
def m7bT : Tree :=
    .leaf
theorem m7b : check few fewMore 7 m7bT ⟨7,7,4,4⟩ = true := by
  decide +kernel
end Erdos1020.FixedLayer.Score.Box
end
