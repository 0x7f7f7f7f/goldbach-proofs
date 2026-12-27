import Conjectures.OddPerfect.ZelinskyZ08.Lucas

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Middle

/-! Prime divisor certificates for the Z12 finite search.
Each witness has order q^j modulo every prime divisor of m.
The product of the distinct certified prime powers exceeds sqrt(m). -/
namespace PC157
open Zed08

def parts (test : ℕ → ℕ → Bool) (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => Nat.ble (Nat.succ m) (Nat.mul a a)
  | k+1, a, c =>
    let w := c % 32
    let j := c / 32 % 128
    let u := 2^(6*w+6)
    let q := c / 4096 % u
    let z := c / 4096 / u
    let h := z % m
    let d := z / m
    let t := if q ≤ 4294967296 then 0 else d / 65536 % 2^(d % 65536)
    let y := if q ≤ 4294967296 then d else d / 2^(16+d % 65536)
    let b := q^j
    let x := if j = 0 then h else digitPow m 22 h b
    Nat.ble (Nat.succ m) (Nat.mul a a) ||
    (test q t && (Nat.gcd a q == 1) &&
      (Nat.gcd (x+m-1) m == 1) &&
      (digitPow m w x q == 1) && parts test m k (a*(b*q)) y)

def validate : ℕ → ℕ → ℕ → Bool
  | 0, p, _ => smallPc p
  | k+1, p, c => if p ≤ 4294967296 then smallPc p else parts (validate k) p 32 1 c

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, c =>
    let w := 2^(8*(c % 32)+8)
    let p := c / 32 % w
    let d := c / 32 / w
    let t := if p ≤ 4294967296 then 0 else d / 65536 % 2^(d % 65536)
    let y := if p ≤ 4294967296 then d else d / 2^(16+d % 65536)
    if c = 0 then [] else
    if validate 20 p t then p :: unpack k y else []

def walk (e : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], n, w =>
    Nat.ble 10000000000000001 w || Nat.ble (Nat.mul n w) 99999999999999 ||
    ((n == 1) && (Nat.ble 1 (Nat.mod (Nat.add w 18446744069414584320) e)))
  | p::ps, n, w =>
    Nat.ble 10000000000000001 w || Nat.ble (Nat.mul n w) 99999999999999 ||
    ((Nat.mod n p == 0) &&
      walk e ps (Nat.div n p) w && walk e ps (Nat.div n p) (Nat.mul w p))

def point (e c : ℕ) : Bool :=
  let y := e+4294967296
  walk e (unpack 80 c) (18446744069414584320*y*(y-1)-3*e) 1

def block : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _+1, [] => true
  | k+1, (e,c)::rs => point e c && block k rs

end PC157

end Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
