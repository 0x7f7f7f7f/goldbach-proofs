import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Fast33

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Middle

namespace WideRows
open Z12Fast

def reject (k a d w : Nat) : Bool :=
  Nat.ble 1 (Nat.mod (Nat.add w a) d) ||
    (let u := Nat.div (Nat.add w a) d
     let v := Nat.div (Nat.sub (Nat.mul a (Nat.sub u 1)) k) w
     Nat.ble 2 (Nat.gcd u (Z12Fast.intervalProduct 9 0)) ||
       Nat.ble 2 (Nat.gcd v (Z12Fast.intervalProduct 9 0)))

def walk (k a d : Nat) : List Nat → Nat → Nat → Bool
  | [], n, w =>
    Nat.ble a w || (Nat.beq n 1 && reject k a d w)
  | p::ps, n, w =>
    Nat.ble a w ||
    (Nat.beq (Nat.mod n p) 0 &&
      walk k a d ps (Nat.div n p) w && walk k a d ps (Nat.div n p) (Nat.mul w p))

def correction (base : Nat) : Nat := if base % 3 = 0 then 1 else 3

def point (t p y c : Nat) : Bool :=
  let base := Nat.mul t (Nat.sub y 1)
  let k := correction base
  let a := Nat.div (Nat.mul base k) 3
  let q := Nat.mul (Nat.mul p y) k
  let d := Nat.sub a q
  let n := Nat.sub (Nat.mul q a) (Nat.mul d k)
  walk k a d (Z12Fast.unpack 80 c) n 1

def dropOdd (p i : Nat) : Bool :=
  let y := Nat.succ (Nat.mul 2 i)
  Nat.ble 2 (Nat.gcd (Nat.sub y 1) p) ||
    Nat.ble 2 (Nat.gcd y (Z12Fast.intervalProduct 9 0)) ||
    (Nat.ble 4097 y && Nat.ble 2 (Nat.gcd y (Z12Fast.intervalProduct 12 0)))

def jump (p b : Nat) : Nat → Nat → Bool
  | 0, a => Nat.ble b a
  | k+1, a => Nat.ble b a || dropOdd p a && jump p b k (Nat.succ a)

def gap (p a b : Nat) := jump p (Nat.div b 2) 512 (Nat.div a 2)

def scan (t p h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, a, c =>
    bif Nat.beq c 0 then gap p a h
    else
      let b := Nat.add a (Nat.mod c 2048)
      let w := Nat.mod (Nat.shiftRight c 11) 4096
      let r := Nat.shiftRight c 23
      gap p a b && point t p b (Nat.mod r (Nat.shiftLeft 1 w)) &&
        scan t p h k (Nat.succ b) (Nat.shiftRight r w)

def Verified (t p a b : Nat) : Prop := ∃ c, scan t p b 180 a c = true

inductive Chain (t p : Nat) : Nat → Nat → Prop
  | leaf {a b : Nat} : Verified t p a b → Chain t p a b
  | join {a b c : Nat} : Chain t p a b → Chain t p b c → Chain t p a c

end WideRows

end Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
