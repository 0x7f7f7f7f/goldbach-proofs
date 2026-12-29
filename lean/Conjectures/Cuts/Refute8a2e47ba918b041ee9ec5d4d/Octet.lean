import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Left
import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Right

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

def cxArr : Array (ℕ → ℤ) := #[sectionX0, sectionX1, sectionX2, sectionX3, sectionX4, sectionX5, sectionX6, sectionX7, sectionX8, sectionX9, sectionX10, sectionX11, sectionX12, sectionX13, sectionX14, sectionX15, sectionX16, sectionX17, sectionX18, sectionX19, sectionX20, sectionX21]
def cx (i : Fin 22) : ℕ → ℤ := cxArr[i.val]'(i.isLt)

def seedExps : Array ℕ := #[225153, 225155, 225820, 225152, 225820, 225155, 225155, 225155, 225153, 225155, 225152, 225154, 225154, 225154, 225153, 225156, 225820, 225157, 225157, 225818, 225154, 225820]
def seedExp (i : Fin 22) : ℕ := seedExps[i.val]'(i.isLt)

def aa (t : ℤ) : ℤ := polyVal ca t 449
def bb (t : ℤ) : ℤ := polyVal cb t 673
def xx (t : ℤ) (i : Fin 22) : ℤ := polyVal (cx i) t 225
def radix : ℤ := 2 ^ 672

/- 只存横坐标。牛顿迭代给出候选纵坐标的编码，随后直接检查等式。 -/
def refineRoot (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => refineRoot m n ((x + m / x) / 2)
def rawY (i : Fin 22) : ℕ :=
  let x := xx radix i
  refineRoot (x^3 + aa radix * x + bb radix).toNat 22 (2 ^ seedExp i)
def biased (i : Fin 22) : ℕ :=
  rawY i + 2^311 * ((2^(672*337) - 1) / (2^672 - 1))
def cy (i : Fin 22) (j : ℕ) : ℤ :=
  ((((biased i) >>> (672 * (336-j))) % 2^312 : ℕ) : ℤ) - 2^311
def yy (t : ℤ) (i : Fin 22) : ℤ := polyVal (cy i) t 337

def checkPoint (i : Fin 22) : Prop :=
  yy radix i ^ 2 = xx radix i ^ 3 + aa radix * xx radix i + bb radix
instance (i : Fin 22) : Decidable (checkPoint i) := by unfold checkPoint; infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp0 : checkPoint 0 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp1 : checkPoint 1 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp2 : checkPoint 2 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp3 : checkPoint 3 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp4 : checkPoint 4 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp5 : checkPoint 5 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp6 : checkPoint 6 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma cp7 : checkPoint 7 := by decide +kernel

end Family22
