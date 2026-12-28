import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Conjectures.Erdos.Oai14Beal.EdwardsPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
Changes for KleinFull: the coefficient field is now the complex numbers.
-/
open OAI.NumberTheory.Beal.Edwards
namespace GKlein.Ed
noncomputable section

structure Point where
  u : ℂ
  v : ℂ

theorem Point.ext {first second : Point}
    (e0 : first.u = second.u)
    (e1 : first.v = second.v) : first = second := by
  cases first; cases second; simp_all

def len (P : Point) : ℝ := ‖P.u‖ ^ 2 + ‖P.v‖ ^ 2

def add (P Q : Point) : Point := ⟨P.u + Q.u, P.v + Q.v⟩
def dil (a : ℂ) (P : Point) : Point := ⟨a * P.u, a * P.v⟩
def det (P Q : Point) : ℂ := P.u * Q.v - P.v * Q.u

def Z (P : Point) : ℂ :=
  let u := P.u; let v := P.v;
  -1728 * (u^11 * v + 11*u^6*v^6 - u*v^11)

def Y (P : Point) : ℂ :=
  let u := P.u; let v := P.v;
  -20736 * (u^20 - 228*u^15*v^5 + 494*u^10*v^10 + 228*u^5*v^15 + v^20)

def X (P : Point) : ℂ :=
  let u := P.u; let v := P.v;
  2985984 * (-u^30 - 522*u^25*v^5 + 10005*u^20*v^10 + 10005*u^10*v^20 +
    522*u^5*v^25 - v^30)

def WZ (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨144 * (u^11 + 66*u^6*v^5 - 11*u*v^10),
   -144 * (11*u^10*v + 66*u^5*v^6 - v^11)⟩

def WY (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨20736*v^4 * (-57*u^15 + 247*u^10*v^5 + 171*u^5*v^10 + v^15),
   20736*u^4 * (-u^15 + 171*u^10*v^5 - 247*u^5*v^10 - 57*v^15)⟩

def polarCoeff1 (P Q : Point) : ℂ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (11 * a * u^10 * v + 66 * a * u^5 * v^6 - a * v^11 + b * u^11 + 66 * b * u^6 * v^5 - 11 *
    b * u * v^10)

def polarCoeff2 (P Q : Point) : ℂ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (10 * a^2 * u^9 * v + 30 * a^2 * u^4 * v^6 + 2 * a * b * u^10 + 72 * a * b * u^5 * v^5 -
    2 * a * b * v^10 + 30 * b^2 * u^6 * v^4 - 10 * b^2 * u * v^9)

def polarCoeff3 (P Q : Point) : ℂ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (9 * a^3 * u^8 * v + 12 * a^3 * u^3 * v^6 + 3 * a^2 * b * u^9 + 54 * a^2 * b * u^4 * v^5
    + 54 * a * b^2 * u^5 * v^4 - 3 * a * b^2 * v^9 + 12 * b^3 * u^6 * v^3 - 9 * b^3 * u * v^8)

def polarCoeff4 (P Q : Point) : ℂ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (8 * a^4 * u^7 * v + 4 * a^4 * u^2 * v^6 + 4 * a^3 * b * u^8 + 32 * a^3 * b * u^3 * v^5 +
    60 * a^2 * b^2 * u^4 * v^4 + 32 * a * b^3 * u^5 * v^3 - 4 * a * b^3 * v^8 + 4 * b^4 * u^6 *
    v^2 - 8 * b^4 * u * v^7)

def polarCoeff5 (P Q : Point) : ℂ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (7 * a^5 * u^6 * v + a^5 * u * v^6 + 5 * a^4 * b * u^7 + 15 * a^4 * b * u^2 * v^5 + 50 *
    a^3 * b^2 * u^3 * v^4 + 50 * a^2 * b^3 * u^4 * v^3 + 15 * a * b^4 * u^5 * v^2 - 5 * a * b^4 *
    v^7 + b^5 * u^6 * v - 7 * b^5 * u * v^6)

def polarCoeff6 (P Q : Point) : ℂ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (42 * a^6 * u^5 * v + a^6 * v^6 + 42 * a^5 * b * u^6 + 36 * a^5 * b * u * v^5 + 225 * a^4
    * b^2 * u^2 * v^4 + 400 * a^3 * b^3 * u^3 * v^3 + 225 * a^2 * b^4 * u^4 * v^2 + 36 * a * b^5 *
    u^5 * v - 42 * a * b^5 * v^6 + b^6 * u^6 - 42 * b^6 * u * v^5)

def polar (P Q : Point) : Form ℂ :=
  ⟨Z P, polarCoeff1 P Q, polarCoeff2 P Q, polarCoeff3 P Q, polarCoeff4 P Q, polarCoeff5 P Q,
   polarCoeff6 P Q,
   polarCoeff5 Q P, polarCoeff4 Q P, polarCoeff3 Q P, polarCoeff2 Q P, polarCoeff1 Q P, Z Q⟩

end
end GKlein.Ed
