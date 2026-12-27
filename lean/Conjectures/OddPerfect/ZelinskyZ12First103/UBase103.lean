import Conjectures.OddPerfect.ZelinskyZ12First103.Defs103
import Conjectures.OddPerfect.ZelinskyZ12First313.Pair

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

/-! Direct test in the short u ranges. At a solution we have
R*(E*u-A) = p*u*(A*(u-1)-1). Monotone iteration bounds both ends
without taking large integer square roots. -/
namespace Z12Gen.Example103
open Z12Reduce Z12Pair Zed08

def stepU (p A E r x : ℕ) := (A+p*x*(A*(x-1)-1)/r)/E

def walk (A E H : ℕ) : ℕ → ℕ → Bool
  | 0, i => decide (H < 2*i+1)
  | t+1, i =>
    let u := 2*i+1
    H < u || ((A*(2*i)-1) % (E*u-A) != 0 && walk A E H t (i+1))

def checkU (lo hi y : ℕ) : Bool :=
  let E := y-13689216
  let A := 13689216*(y-1)
  let p := 41067645*y
  let L := stepU p A E hi (stepU p A E hi (A/E))
  let H := stepU p A E lo (stepU p A E lo (stepU p A E lo (2*A/E)))
  walk A E H 100 (L/2)

def oddCheck (lo hi i : ℕ) : Bool :=
  let y := 2*i+1
  Nat.gcd 13689215 (y-1) != 1 || !(gcdSmall 9 y) || checkU lo hi y

def segment (lo hi a b : ℕ) := allBetween (oddCheck lo hi) 22 a b

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
