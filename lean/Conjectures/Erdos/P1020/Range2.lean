import Conjectures.Erdos.P1020.Layer7

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
def m8dT : Tree :=
    .r 14 (.m 15 (.r 10 (.m 11 (.r 8 (.m 9 (.r 7 (.m 8 .leaf .leaf) (.m 8 .leaf .leaf)) (.r 7
    .leaf .leaf)) (.m 9 (.m 8 (.r 9 .leaf .leaf) (.r 9 .leaf .leaf)) (.r 9 .leaf .leaf))) (.r 8
    (.r 7 (.m 13 .leaf .leaf) (.m 13 .leaf .leaf)) (.m 13 (.r 9 .leaf .leaf) (.r 9 .leaf
    .leaf)))) (.m 11 (.m 9 (.r 12 (.m 8 .leaf .leaf) .leaf) (.r 12 (.m 10 .leaf .leaf) .leaf))
    (.r 12 (.m 13 .leaf .leaf) (.m 13 .leaf .leaf)))) (.r 10 (.r 8 (.m 19 (.r 7 (.m 17 .leaf
    .leaf) .leaf) (.r 7 .leaf .leaf)) (.m 19 (.r 9 .leaf .leaf) (.r 9 .leaf .leaf))) (.r 12 (.m
    19 (.m 17 .leaf .leaf) (.r 11 .leaf .leaf)) (.m 19 .leaf .leaf)))) (.m 15 (.m 11 (.m 9 (.r
    19 (.r 17 (.m 8 .leaf .leaf) .leaf) .leaf) (.r 19 (.r 17 .leaf .leaf) .leaf)) (.r 19 (.m 13
    (.r 17 .leaf .leaf) (.r 17 .leaf .leaf)) (.m 13 .leaf .leaf))) (.r 19 (.m 19 (.r 17 (.m 17
    .leaf .leaf) .leaf) (.r 17 .leaf .leaf)) (.m 19 .leaf .leaf)))
theorem m8d : check many manyMore 8 m8dT ⟨8,23,7,23⟩ = true := by
  decide +kernel
def m24bT : Tree :=
    .m 48 (.m 36 (.m 30 .leaf .leaf) .leaf) (.m 98 .leaf .leaf)
theorem m24b : check many manyMore 7 m24bT ⟨24,0,4,4⟩ = true := by
  decide +kernel
def m4eT : Tree :=
    .r 48 .leaf .leaf
theorem m4e : check few fewMore 10 m4eT ⟨4,4,24,0⟩ = true := by
  decide +kernel
def m3cT : Tree :=
    .r 5 .leaf .leaf
theorem m3c : check few fewMore 10 m3cT ⟨3,3,5,6⟩ = true := by
  decide +kernel
def m7cT : Tree :=
    .r 5 .leaf .leaf
theorem m7c : check few fewMore 7 m7cT ⟨7,7,5,6⟩ = true := by
  decide +kernel
def m5bT : Tree :=
    .leaf
theorem m5b : check few fewMore 7 m5bT ⟨5,5,4,4⟩ = true := by
  decide +kernel
def m2aT : Tree :=
    .leaf
theorem m2a : check few fewTwo 6 m2aT ⟨2,2,3,3⟩ = true := by
  decide +kernel
end Erdos1020.FixedLayer.Score.Box
end
