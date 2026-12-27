import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt

namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
abbrev G := GaussianInt

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def N (x : G) : ℕ := x.norm.natAbs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Form where
  a : G
  b : G
  d : G
  e : G

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def V (f : Form) (p q : G) : G :=
  f.a*p^3 + 3*f.b*p^2*q + 3*f.d*p*q^2 + f.e*q^3

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def H (f : Form) (p q : G) : G :=
  (f.b^2 - f.a*f.d)*p^2 + (f.b*f.d - f.a*f.e)*p*q + (f.d^2 - f.b*f.e)*q^2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def M (f : Form) : G := f.b^2 - f.a*f.d

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def U2 (f : Form) : G := 2*f.b^3 - 3*f.a*f.b*f.d + f.a^2*f.e

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Disc (f : Form) : G :=
  (f.a*f.e)^2 - 6*f.a*f.b*f.d*f.e + 4*f.a*f.d^3 + 4*f.b^3*f.e - 3*(f.b*f.d)^2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Input (k0 : ℕ) (x y c : G) : Prop where
  hx : 2 ≤ N x
  hy : N y < 2^101
  hc : 2 ≤ N c
  bound : N c ^ (k0*2+1) < 2^194
  cop : IsCoprime x c
  eqn : y^2 - (c^k0)^2*c = x^3

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Hit (k0 : ℕ) (c : G) (f : Form) (p q : G) : Prop where
  dc : Disc f = 4*c
  ma : N (M f) ^ 2 ≤ 4 * N c
  aa : N f.a ^ 4 ≤ 1024 * N c
  even : (2 : G) ∣ U2 f
  value : V f p q = -(c^k0)
  minH : 2 ≤ N (H f p q)
  cop : IsCoprime (H f p q) c
  prim : IsCoprime p q
  small : N q ≤ 160000^2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Reg (z : G) : Prop := 0 < z.re ∧ 0 ≤ z.im

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Rep (z t : G) : Prop :=
  (0 ≤ (z * star t).re ∧ (z * star t).re < t.norm) ∧
  (0 ≤ (z * star t).im ∧ (z * star t).im < t.norm)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Canon (f : Form) : Prop :=
  (Reg f.a ∧ Rep f.b f.a) ∨
  (f.a = 0 ∧ Reg f.b ∧ Rep f.d (2 * f.b))

end QuarticOdd
