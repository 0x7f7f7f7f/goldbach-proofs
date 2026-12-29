import Mathlib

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

namespace EllipticCurveRank

structure RatEllipticCurve : Type where
  A : ℤ
  B : ℤ
  reduced (p : ℕ) : p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
  Δ_ne_zero : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0

open Module (finrank)
open WeierstrassCurve

namespace RatEllipticCurve

/-- Convert the structure `RatEllipticCurve` to a Weierstrass curve. -/
def toWeierstrass (E : RatEllipticCurve) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := E.A, a₆ := E.B }

/-- The rank of an elliptic curve over ℚ. -/
noncomputable abbrev rank (E : RatEllipticCurve) : ℕ := finrank ℤ E.toWeierstrass.Point

open WeierstrassCurve in
instance (E : RatEllipticCurve) : E.toWeierstrass.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by
    convert mul_ne_zero (show (-16 : ℚ) ≠ 0 by norm_num) (Int.cast_ne_zero.mpr E.Δ_ne_zero)
    simp_rw [toWeierstrass, Δ, b₂, b₄, b₆, Int.cast_add, Int.cast_mul, Int.cast_pow]
    ring

end RatEllipticCurve

def coords (E : RatEllipticCurve) : ℤ × ℤ := (E.A, E.B)

theorem coords_injective : Function.Injective coords := by
  rintro ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

end EllipticCurveRank
