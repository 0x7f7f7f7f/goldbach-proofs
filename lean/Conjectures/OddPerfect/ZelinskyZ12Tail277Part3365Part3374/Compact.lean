import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Fast33

namespace Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
/- Local Z11 checker. Each non-skipped prime has a verified certificate for
   a bound on u, or for the divisor list of P*T-3*(T-P). -/
namespace Z11Compact

def composite (x : Nat) : Bool :=
  bif Nat.ble x 256 then Nat.ble 2 (Nat.gcd x (Z12Fast.intervalProduct 4 0)) else
  bif Nat.ble x 65536 then Nat.ble 2 (Nat.gcd x (Z12Fast.intervalProduct 8 0)) else
  Nat.ble 2 (Nat.gcd x (Z12Fast.intervalProduct 10 0))

def drop (P x : Nat) := Nat.ble 1 (Nat.mod 3 (Nat.gcd P (Nat.sub x 1))) || composite x

def jump (P b : Nat) : Nat → Nat → Bool
  | 0, a => Nat.ble b a
  | k+1, a => Nat.ble b a ||
    (drop P (Nat.succ (Nat.mul 2 a)) && jump P b k (Nat.succ a))

def gap (P a b : Nat) := jump P (Nat.div b 2) 700 (Nat.div a 2)

def reject (m T D w : Nat) : Bool :=
  Nat.ble 1 (Nat.mod (Nat.add w T) D) ||
    (let u := Nat.div (Nat.add w T) D
     let f := Nat.sub (Nat.mul T (Nat.sub u 1)) 3
     let v := Nat.div f w
     Nat.ble u m || Nat.ble v u || Nat.ble 1 (Nat.mod f w) ||
       composite u || composite v)

def walk (m T D : Nat) : List Nat → Nat → Nat → Bool
  | [], n, w =>
    Nat.ble T w || (Nat.beq n 1 && reject m T D w)
  | p::ps, n, w =>
    Nat.ble T w ||
    (Nat.beq (Nat.mod n p) 0 &&
      walk m T D ps (Nat.div n p) w && walk m T D ps (Nat.div n p) (Nat.mul w p))

def direct (T D hi : Nat) : Nat → Nat → Bool
  | 0, x => Nat.ble (Nat.succ hi) x
  | k+1, x => Nat.ble (Nat.succ hi) x ||
    (Nat.ble 1 (Nat.mod (Nat.sub (Nat.mul T (Nat.sub x 1)) 3)
        (Nat.sub (Nat.mul D x) T)) && direct T D hi k (Nat.add x 2))

def raised (T D s : Nat) : Nat :=
  let h := Nat.div (Nat.sub (Nat.mul 2 T) 1) D
  let r := max s (Nat.sub (Nat.mul 2 s) h)
  bif Nat.ble (Nat.succ T) (Nat.mul D r) then
    min h (Nat.div (Nat.mul T r) (Nat.sub (Nat.mul D r) T))
  else h

def start (m T D : Nat) : Nat := max (Nat.succ m) (Nat.succ (Nat.div T D))

def bySum (m T D s : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.mul (Nat.mul T 2) s) D) (Nat.mod (Nat.add T 3) D) &&
  Nat.ble (Nat.succ s) (Nat.div D (Nat.gcd D (Nat.mul T 2))) &&
  direct T D (raised T D s) 64 (Nat.succ (Nat.mul 2 (Nat.div (start m T D) 2)))

def point (P T m c : Nat) : Bool :=
  let D := Nat.sub T P
  bif Nat.beq (Nat.mod c 2) 0 then bySum m T D (Nat.div c 2)
  else walk m T D (Z12Fast.unpack 80 (Nat.div c 2)) (Nat.sub (Nat.mul P T) (Nat.mul D 3)) 1

def scan (P T h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, a, c =>
    bif Nat.beq c 0 then gap P a h
    else
      let b := Nat.add a (Nat.mod c 2048)
      let w := Nat.mod (Nat.shiftRight c 11) 4096
      let r := Nat.shiftRight c 23
      gap P a b &&
        point (Nat.mul P b) (Nat.mul T (Nat.sub b 1)) b (Nat.mod r (Nat.shiftLeft 1 w)) &&
        scan P T h k (Nat.succ b) (Nat.shiftRight r w)

def batch (P T h : Nat) : Nat → List Nat → Bool
  | a, [] => Nat.ble h a
  | a, c::cs => scan P T (min h (Nat.add a 1200)) 300 a c &&
      batch P T h (Nat.add a 1200) cs

def finish (r P T : Nat) := ((r+2)*T-1)/(T-P)+1

inductive Ys (P T : Nat) : Nat → Nat → Prop
  | leaf {a b : Nat} (cs : List Nat) : batch P T b a cs = true → Ys P T a b
  | join {a b c : Nat} : Ys P T a b → Ys P T b c → Ys P T a c

inductive Xs (P T : Nat) : Nat → Nat → Prop
  | hole {a b : Nat} : gap P a b = true → Xs P T a b
  | step {a x : Nat} : gap P a x = true →
      Ys (P*x) (T*(x-1)) (start x (T*(x-1)) (T*(x-1)-P*x)) (finish 1 (P*x) (T*(x-1))) →
      Xs P T a (x+1)
  | join {a b c : Nat} : Xs P T a b → Xs P T b c → Xs P T a c

def Row (P T m : Nat) := Xs P T (start m T (T-P)) (finish 2 P T)

end Z11Compact

end Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374
