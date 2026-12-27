import Conjectures.GaussianBeal.CubesFive.SieveGate0
import Conjectures.GaussianBeal.CubesFive.SieveGate1
import Conjectures.GaussianBeal.CubesFive.SieveGate2
import Conjectures.GaussianBeal.CubesFive.SieveGate3
import Conjectures.GaussianBeal.CubesFive.SieveGate4
import Conjectures.GaussianBeal.CubesFive.SieveGate5
import Conjectures.GaussianBeal.CubesFive.SieveGate6
import Conjectures.GaussianBeal.CubesFive.SieveGate7

namespace CubesFive.Scan

def gates : List Gate := gg0 ++ gg1 ++ gg2 ++ gg3 ++ gg4 ++ gg5 ++ gg6 ++ gg7

theorem gatesOK : gates.all certified = true := by
  simp only [gates,List.all_append,valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7,Bool.and_true]

def options (k d : Nat) : List Nat :=
  if d = 0 then (if k=0 then [0,2,3] else [0,1,4]) else
  if d=1 ∨ d=4 then (if k=0 then [1,2] else [1,3]) else
    (if k=0 then [3,4] else [2,4])

def localOK (k d e : Nat) :=
  !(sqList 25 25).testBit ((12*27^k*e^5 % 25+25-3*d^10 % 25) % 25) ||
  (options k (d % 5)).contains (e % 5)

set_option maxHeartbeats 1500000 in
theorem all25 : spanB (fun k => spanB (fun d => spanB (localOK k d) 0 25) 0 25) 0 2 = true :=
  by decide +kernel

theorem local5 {k s x y : Nat} {d e t : GaussianInt} (hk : k ≤ 1)
    (h : t^2 + 3*d^(2*5) = 12*27^k*e^5) (hx : d.re = x) (hy : d.im = y)
    (hs : (s*s+1) % 25=0) :
    val 25 s e % 5 ∈ options k (((x+s*y) % 25) % 5) := by
  have hp : 0 < 25 := by decide
  have h1 := project h hp hs
  have h2 := res_sub hp h1
  have h3 : (sqList 25 25).testBit (val 25 s t ^ 2 % 25) = true :=
    sqBit (val_lt hp _ _)
  rw [← h2] at h3
  have h4 := readSpan all25 (Nat.zero_le k) (by omega)
  have h5 := readSpan h4 (Nat.zero_le (val 25 s d)) (by rw [Nat.zero_add]; exact val_lt hp _ _)
  have h6 := readSpan h5 (Nat.zero_le (val 25 s e)) (by rw [Nat.zero_add]; exact val_lt hp _ _)
  change (sqList 25 25).testBit
    ((12*27^k*(val 25 s e)^5 % 25 + 25 - 3*(val 25 s d)^10 % 25) % 25) = true at h3
  simp only [localOK,h3,Bool.not_true,Bool.false_or] at h6
  rw [← val_natCast (e := s) hp hx hy]
  exact List.mem_of_elem_eq_true h6

def stepR (u i j : Nat) : Nat := (10*u + 18*(i+j)) % 15
def stepI (v i j : Nat) : Nat := (10*v + 6*(4*i+j)) % 15
def liftR (a b : Nat) : Nat := a + 15*((a+b+1) % 2)

def extra (k x y A B : Nat) : Nat :=
  let i := (x*x+2*x*y+16470 - (y*y+A+B))/30
  let j := (2*x*y+y*y+A+16470 - (x*x+B))/30
  if k=0 ∧ i < 1099 ∧ j < 1099 ∧ 15*i+A+y*y = 15*j+x*x ∧
      15*i+15*j+B=2*x*y+16470 then
    1 <<< (j*1628 + 192 + i)
  else 0

def test (k x y A B n : Nat) : Bool :=
  sieveN k x y A B gates n == extra k x y A B

def groupOK (k x y u v packed : Nat) : Bool :=
  let n := (packed >>> (6*(4*(u+3*v)+y % 4))) % 64
  (options k (((x+7*y) % 25) % 5)).all (fun i =>
    (options k (((x+18*y) % 25) % 5)).all (fun j =>
      let B := stepI v i j
      test k x y (liftR (stepR u i j) B) B n))

def axes : List (Nat × Nat) := [(1,0),(2,0),(0,1),(0,2)]

def check (x y s t : Nat) : Bool :=
  decide (2^68 ≤ (x*x+y*y)^5) ||
    (((x % 3 == 0 && y % 3 == 0) || groupOK 0 x y ((x*x-y*y) % 3) ((2*x*y) % 3) s) &&
     (!(x % 3 == 0 && y % 3 == 0 && decide ((x*x+y*y)^5 < 2^64)) ||
       axes.all (fun z => groupOK 1 x y z.1 z.2 t)))

abbrev Task := Nat × Nat × Nat

def run (u : Task) : Bool :=
  spanB (fun y => decide (u.1 / 32 < y) || check (u.1 / 32) y u.2.1 u.2.2)
    (4*(u.1 % 32)) 4

end CubesFive.Scan
