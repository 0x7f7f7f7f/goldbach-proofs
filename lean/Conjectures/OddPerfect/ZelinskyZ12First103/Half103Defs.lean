import Conjectures.OddPerfect.ZelinskyZ12First103.Defs103
import Conjectures.OddPerfect.ZelinskyZ12First313.Middle

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Gen.Example103
open Z12Pair Zed08

/-- Half-sums in the radical interval [l,h], restricted to the residue
class forced by the pair equation. The inverse hint is checked explicitly. -/
def scanHalf (P T l h : ℕ) : Bool :=
  let D := T-P
  let L := (D*l + (T+3)*P)/(2*T*P)
  let U := (D*h + (T+3)*P)/(2*T*P)
  let g := Nat.gcd D (2*T)
  let M := D/g
  let r := (T+3)/g * hint D 64 D (2*T % D) 0 1 + M - (L % M)
  let b := L + r % M
  (2*T)*b % D == (T+3) % D &&
    allBetween (fun i => skipsSum D T (b+M*i)) 18 0 ((U+M-b)/M)

def scanY (l h y : ℕ) : Bool :=
  !(gcdSmall 8 y) || 3 % Nat.gcd 41067645 (y-1) != 0 || !(couldPrime y) ||
    scanHalf (41067645*y) (41067648*(y-1)) l h

def scanBox (b : Rect) : Bool :=
  allBetween (fun i => scanY b.lo b.hi (2*i+1)) 20 (b.y0/2) ((b.y1+1)/2)

def scanIndex (i : ℕ) : Bool := scanBox (boxes.getD i ⟨0,0,0,0⟩)

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
