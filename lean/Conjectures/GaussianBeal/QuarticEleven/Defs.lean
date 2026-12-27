import Mathlib

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticNineteen.Defs.

namespace GQ11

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

structure Input (x y c : G) : Prop where
  hx : 2 ≤ N x
  hy : N y < 2^101
  hc : 2 ≤ N c
  bound : N c ≤ 1024
  cop : IsCoprime x c
  eqn : y^2 - c^11 = x^3
  fourth : ∃ n : ℕ, N (c^11 + x^3) = n^4

structure Hit (c : G) (f : Form) (p q : G) : Prop where
  dc : Disc f = 4*c
  ma : N (M f) ^ 2 ≤ 4 * N c
  aa : N f.a ^ 4 ≤ 1024 * N c
  even : (2 : G) ∣ U2 f
  value : V f p q = -(c^5)
  minH : 2 ≤ N (H f p q)
  cop : IsCoprime (H f p q) c
  prim : IsCoprime p q
  small : N q ≤ 160000^2
  fourth : ∃ n : ℕ, N (c^11 + (H f p q)^3) = n^4

def Reg (z : G) : Prop := 0 < z.re ∧ 0 ≤ z.im

def Rep (z t : G) : Prop :=
  (0 ≤ (z * star t).re ∧ (z * star t).re < t.norm) ∧
  (0 ≤ (z * star t).im ∧ (z * star t).im < t.norm)

def Canon (f : Form) : Prop :=
  (Reg f.a ∧ Rep f.b f.a) ∨
  (f.a = 0 ∧ Reg f.b ∧ Rep f.d (2 * f.b))

end GQ11
