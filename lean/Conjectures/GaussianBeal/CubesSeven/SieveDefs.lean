import Conjectures.GaussianBeal.CubesSeven.SieveBase

namespace CubesSeven.Scan

def gates : List Gate := [
  ⟨5,2,3,9,342⟩,
  ⟨5,3,4,9,342⟩,
  ⟨13,5,4,7,132⟩,
  ⟨13,8,6,7,132⟩,
  ⟨17,4,14,7,101⟩,
  ⟨17,13,12,7,101⟩,
  ⟨29,12,11,6,59⟩,
  ⟨29,17,13,6,59⟩,
  ⟨37,6,22,6,47⟩,
  ⟨37,31,16,6,47⟩,
  ⟨41,9,7,6,42⟩,
  ⟨41,32,19,6,42⟩,
  ⟨53,23,14,5,33⟩,
  ⟨53,30,49,5,33⟩,
  ⟨61,11,27,5,29⟩,
  ⟨61,50,8,5,29⟩,
  ⟨73,27,47,5,24⟩,
  ⟨73,46,45,5,24⟩,
  ⟨89,34,1,4,20⟩,
  ⟨89,55,55,4,20⟩,
  ⟨97,22,79,4,18⟩,
  ⟨97,75,8,4,18⟩,
  ⟨101,10,51,4,17⟩,
  ⟨101,91,96,4,17⟩,
  ⟨109,33,70,4,16⟩,
  ⟨109,76,88,4,16⟩,
  ⟨113,15,17,4,16⟩,
  ⟨113,98,84,4,16⟩,
  ⟨137,37,38,4,13⟩,
  ⟨137,100,101,4,13⟩,
  ⟨149,44,63,4,12⟩,
  ⟨149,105,59,4,12⟩,
  ⟨157,28,103,4,11⟩,
  ⟨157,129,99,4,11⟩,
  ⟨173,80,129,3,10⟩,
  ⟨173,93,60,3,10⟩,
  ⟨181,19,76,3,10⟩]

theorem gatesOK : gates.all GateOK = true := by decide +kernel

def extra (k x y : Nat) : Nat :=
  if k = 0 ∧ (x*x-y*y)/3 + 684 < 1369 ∧ (2*x*y)/3 + 684 < 1369 then
    1 <<< (((2*x*y)/3 + 684)*2384 + 340 + ((x*x-y*y)/3 + 684))
  else 0

def test (k x y A B packed : Nat) : Bool :=
  sieveN 7 k x y A B gates ((packed >>> (6*(if k=0 then y else 9*y+A+3*B))) % 64) == extra k x y

def check (x y s t : Nat) : Bool :=
  decide (2^82 ≤ (x*x+y*y)^7) ||
    (test 0 x y ((x*x-y*y) % 3) ((2*x*y) % 3) s &&
     (!(x % 3 == 0 && y % 3 == 0) ||
       spanB (fun A => spanB (fun B => test 1 x y A B t) 0 3) 0 3))

abbrev Task := Nat × Nat × Nat

def run (u : Task) : Bool :=
  spanB (fun y => decide (u.1 / 128 < y) || check (u.1 / 128) y u.2.1 u.2.2)
    (4*(u.1 % 128)) 4

end CubesSeven.Scan
