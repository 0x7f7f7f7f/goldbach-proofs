import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Fast33

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
namespace Z12Halt79
open Z12Fast

/-- Only evaluate the two additional gcds on divisors passing the congruence. -/
def reject (a d w : Nat) : Bool :=
  Nat.ble 1 (Nat.mod (Nat.add w a) d) ||
    (let u := Nat.div (Nat.add w a) d
     let v := Nat.div (Nat.sub (Nat.mul a (Nat.sub u 1)) 3) w
     Nat.ble 2 (Nat.gcd u (Z12Fast.intervalProduct 16 0)) ||
       Nat.ble 2 (Nat.gcd v (Z12Fast.intervalProduct 16 0)))

def walk (a d : Nat) : List Nat → Nat → Nat → Bool
  | [], n, w =>
    Nat.ble a w || (Nat.beq n 1 && reject a d w)
  | p::ps, n, w =>
    Nat.ble a w ||
    (Nat.beq (Nat.mod n p) 0 &&
      walk a d ps (Nat.div n p) w && walk a d ps (Nat.div n p) (Nat.mul w p))

end Z12Halt79
namespace Z12Summit
open Z12Halt79 (walk reject)
def dropOdd (i : Nat) : Bool :=
  let y := Nat.succ (Nat.mul 2 i)
  Nat.ble 2 (Nat.gcd (Nat.sub y 1) 27874645) ||
    Nat.ble 2 (Nat.gcd y (Z12Fast.intervalProduct 8 0)) ||
    Nat.ble 2 (Nat.gcd y Z12Fast.smallPrimeProduct)

def jump (b : Nat) : Nat → Nat → Bool
  | 0, a => Nat.ble b a
  | k+1, a => Nat.ble b a || dropOdd a && jump b k (Nat.succ a)

def gap (a b : Nat) := jump (Nat.div b 2) 1024 (Nat.div a 2)

def point (x y c : Nat) : Bool :=
  let a := Nat.mul (Nat.mul 90112 (Nat.sub x 1)) (Nat.sub y 1)
  let p := Nat.mul (Nat.mul 90015 x) y
  let d := Nat.sub a p
  let n := Nat.sub (Nat.mul p a) (Nat.mul d 3)
  walk a d (Z12Fast.unpack 80 c) n 1

def scan (x h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, a, c =>
    bif Nat.beq c 0 then gap a h
    else
      let b := Nat.add a (Nat.mod c 2048)
      let w := Nat.mod (Nat.shiftRight c 11) 4096
      let r := Nat.shiftRight c 23
      gap a b && point x b (Nat.mod r (Nat.shiftLeft 1 w)) &&
        scan x h k (Nat.succ b) (Nat.shiftRight r w)

def batch (x h : Nat) : Nat → List Nat → Bool
  | a, [] => Nat.ble h a
  | a, c::cs => scan x (min h (Nat.add a 2000)) 180 a c && batch x h (Nat.add a 2000) cs

def Verified (x a b : Nat) : Prop := ∃ cs, batch x b a cs = true

inductive Chain (x : Nat) : Nat → Nat → Prop
  | leaf {a b : Nat} : Verified x a b → Chain x a b
  | join {a b c : Nat} : Chain x a b → Chain x b c → Chain x a c

end Z12Summit

end Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1
