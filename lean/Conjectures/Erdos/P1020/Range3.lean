import Conjectures.Erdos.P1020.Layer7

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
def m24eT : Tree :=
    .r 48 (.m 48 (.r 36 (.m 36 (.r 30 (.m 30 .leaf .leaf) .leaf) (.r 30 .leaf .leaf)) (.m 36 (.m
    30 .leaf .leaf) .leaf)) (.r 36 (.m 98 (.r 30 (.m 73 .leaf .leaf) .leaf) (.r 30 (.m 198 .leaf
    .leaf) (.m 198 .leaf .leaf))) (.m 98 (.m 73 .leaf .leaf) (.m 198 .leaf .leaf)))) (.m 48 (.m
    36 (.r 98 (.m 30 (.r 73 .leaf .leaf) .leaf) (.m 30 (.r 198 .leaf .leaf) (.r 198 .leaf
    .leaf))) (.r 98 (.r 73 .leaf .leaf) (.r 198 .leaf .leaf))) (.r 98 (.m 98 (.r 73 (.m 73 .leaf
    .leaf) (.m 73 .leaf .leaf)) (.r 73 (.m 198 .leaf (.r 61 .leaf .leaf)) (.m 198 .leaf .leaf)))
    (.m 98 (.m 73 (.r 198 (.m 61 .leaf .leaf) (.m 61 .leaf .leaf)) (.r 198 .leaf .leaf)) (.r 198
    (.m 198 (.r 148 .leaf .leaf) (.r 148 .leaf .leaf)) (.m 198 (.m 148 .leaf .leaf) (.r 398
    .leaf (.m 398 .leaf .leaf)))))))
theorem m24e : check many manyCorner 8 m24eT ⟨24,0,24,0⟩ = true := by
  decide +kernel
def m3dT : Tree :=
    .r 14 (.r 10 (.r 8 (.r 7 .leaf .leaf) .leaf) (.r 12 .leaf .leaf)) (.r 19 .leaf .leaf)
theorem m3d : check few fewMore 10 m3dT ⟨3,3,7,23⟩ = true := by
  decide +kernel
def m5dT : Tree :=
    .r 14 (.r 10 (.r 8 (.r 7 .leaf .leaf) .leaf) .leaf) .leaf
theorem m5d : check few fewMore 10 m5dT ⟨5,5,7,23⟩ = true := by
  decide +kernel
def m5eT : Tree :=
    .r 48 .leaf .leaf
theorem m5e : check few fewMore 10 m5eT ⟨5,5,24,0⟩ = true := by
  decide +kernel
def m5cT : Tree :=
    .r 5 .leaf .leaf
theorem m5c : check few fewMore 10 m5cT ⟨5,5,5,6⟩ = true := by
  decide +kernel
def m3bT : Tree :=
    .leaf
theorem m3b : check few fewMore 7 m3bT ⟨3,3,4,4⟩ = true := by
  decide +kernel
def m6aT : Tree :=
    .leaf
theorem m6a : check few fewMore 6 m6aT ⟨6,6,3,3⟩ = true := by
  decide +kernel
def m2bT : Tree :=
    .leaf
theorem m2b : check few fewTwo 7 m2bT ⟨2,2,4,4⟩ = true := by
  decide +kernel
end Erdos1020.FixedLayer.Score.Box
end
