import Mathlib

namespace GQ7H

abbrev G := GaussianInt

def N (x : G) : ℕ := x.norm.natAbs

structure Form where
  a : G
  b : G
  d : G
  e : G

def V (f : Form) (p q : G) : G :=
  f.a*p^3 + 3*f.b*p^2*q + 3*f.d*p*q^2 + f.e*q^3

def H (f : Form) (p q : G) : G :=
  (f.b^2 - f.a*f.d)*p^2 + (f.b*f.d - f.a*f.e)*p*q + (f.d^2 - f.b*f.e)*q^2

def M (f : Form) : G := f.b^2 - f.a*f.d

def U2 (f : Form) : G := 2*f.b^3 - 3*f.a*f.b*f.d + f.a^2*f.e

def Disc (f : Form) : G :=
  (f.a*f.e)^2 - 6*f.a*f.b*f.d*f.e + 4*f.a*f.d^3 + 4*f.b^3*f.e - 3*(f.b*f.d)^2

/-- A half-Jacobian with an integral multiple of the original cubic removed. -/
def J (f : Form) (p q : G) : G :=
  (f.b^3 - 2*f.a*f.b*f.d)*p^3 - 3*f.a*f.d^2*p^2*q +
    3*(f.b^2*f.e - f.a*f.d*f.e - f.b*f.d^2)*p*q^2 +
    (f.b*f.d*f.e - f.d^3 - f.a*f.e^2)*q^3

def UAt (f : Form) (p q : G) : G :=
  2*J f p q + (f.b*f.d+f.a*f.e)*V f p q

def Minimal (c : G) (f : Form) : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ C^2 = (N c : ℝ) ∧ 0 ≤ L ∧ L^2 ≤ 8*C ∧
    2*L^3 = (N (U2 f) : ℝ) + 4*C*(N f.a : ℝ) + 6*L*(N (M f) : ℝ) ∧
    ∀ r s : G, IsCoprime r s →
      2*L^3 ≤ (N (UAt f r s) : ℝ) + 4*C*(N (V f r s) : ℝ) + 6*L*(N (H f r s) : ℝ)

def Fourth (x : G) : Prop := ∃ z : G, 2 ≤ N z ∧ (x = z^4 ∨ x = -(z^4))

structure Input (x y c : G) : Prop where
  hx : 2 ≤ N x
  hy : N y < 2^65
  hc : 2 ≤ N c
  bound : N c ≤ 93000 ∧ 31238 < N c ∧ (2 ∣ N c → N c ≤ 47000 ∧ ¬ 4 ∣ N c)
  cop : IsCoprime x c
  eqn : y^2 - c^7 = x^3
  congruent : Fourth (x^3+c^7)
  height : N (x^3+c^7) < 2^129
  heightC : N c ^ 7 < 2^120

structure Hit (c : G) (f : Form) (p q : G) : Prop where
  dc : Disc f = 4*c
  ma : N (M f) ^ 2 ≤ 4 * N c
  aa : N f.a ^ 4 ≤ 1024 * N c
  even : (2 : G) ∣ U2 f
  value : V f p q = -(c^3)
  minH : 2 ≤ N (H f p q)
  cop : IsCoprime (H f p q) c
  prim : IsCoprime p q
  small : N q ≤ 160000^2
  sharp : 31239 ≤ N c → N q ≤ 650^2
  congruent : Fourth ((H f p q)^3+c^7)
  height : N ((H f p q)^3+c^7) < 2^129
  heightC : N c ^ 7 < 2^120
  minimal : Minimal c f

def Reg (z : G) : Prop := 0 < z.re ∧ 0 ≤ z.im

def Rep (z t : G) : Prop :=
  (0 ≤ (z * star t).re ∧ (z * star t).re < t.norm) ∧
  (0 ≤ (z * star t).im ∧ (z * star t).im < t.norm)

def front (z : G) : Bool := decide (0 < z.re ∨ z.re = 0 ∧ 0 ≤ z.im)

def stride (a : G) : G :=
  if a.re % 2 = 0 ∧ a.im % 2 = 0 then 1 else
  if a.re % 2 = 1 ∧ a.im % 2 = 1 then ⟨1,1⟩ else 2

def orient (a : G) : G := star (a^2 * stride a)

def Canon (f : Form) : Prop :=
  (Reg f.a ∧ Rep f.b f.a ∧ front ((U2 f)*orient f.a) = true) ∨
  (f.a = 0 ∧ Reg f.b ∧ Rep f.d (2 * f.b))

end GQ7H
