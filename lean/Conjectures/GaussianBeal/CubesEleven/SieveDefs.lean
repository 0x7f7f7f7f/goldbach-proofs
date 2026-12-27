import Conjectures.GaussianBeal.CubesEleven.SieveBase

namespace CubesEleven.Scan

def gates : List Gate := [
  ⟨5,2,5,9,401⟩,
  ⟨5,3,5,9,401⟩,
  ⟨13,5,12,7,154⟩,
  ⟨13,8,5,7,154⟩,
  ⟨17,4,15,7,118⟩,
  ⟨17,13,8,7,118⟩,
  ⟨29,12,27,6,69⟩,
  ⟨29,17,24,6,69⟩,
  ⟨37,6,36,6,55⟩,
  ⟨37,31,6,6,55⟩,
  ⟨41,9,23,6,49⟩,
  ⟨41,32,39,6,49⟩,
  ⟨53,23,8,5,38⟩,
  ⟨53,30,28,5,38⟩,
  ⟨61,11,44,5,33⟩,
  ⟨61,50,4,5,33⟩,
  ⟨73,27,47,5,28⟩,
  ⟨73,46,45,5,28⟩,
  ⟨89,34,53,5,23⟩,
  ⟨89,55,67,5,23⟩,
  ⟨97,22,19,5,21⟩,
  ⟨97,75,67,5,21⟩,
  ⟨101,10,61,5,20⟩,
  ⟨101,91,97,5,20⟩,
  ⟨109,33,11,4,19⟩,
  ⟨109,76,73,4,19⟩,
  ⟨113,15,54,4,18⟩,
  ⟨113,98,94,4,18⟩,
  ⟨137,37,107,4,15⟩,
  ⟨137,100,14,4,15⟩,
  ⟨149,44,49,4,14⟩,
  ⟨149,105,79,4,14⟩,
  ⟨157,28,108,4,13⟩,
  ⟨157,129,116,4,13⟩,
  ⟨173,80,67,4,12⟩,
  ⟨173,93,3,4,12⟩,
  ⟨181,19,52,4,12⟩]

theorem gatesOK : gates.all GateOK = true := by decide +kernel

def extra (k x y : Nat) : Nat :=
  if k = 0 ∧ (x*x-y*y)/3 + 830 < 1661 ∧ (2*x*y)/3 + 830 < 1661 then
    1 <<< (((2*x*y)/3 + 830)*2676 + 340 + ((x*x-y*y)/3 + 830))
  else 0

def test (k x y A B packed : Nat) : Bool :=
  sieveN 11 k x y A B gates ((packed >>> (6*(if k=0 then y else 9*y+A+3*B))) % 64) == extra k x y

def check (x y s t : Nat) : Bool :=
  decide (2^122 ≤ (x*x+y*y)^11) ||
    (test 0 x y ((x*x-y*y) % 3) ((2*x*y) % 3) s &&
     (!(x % 3 == 0 && y % 3 == 0 && decide ((x*x+y*y)^11 < 2^115)) ||
       spanB (fun A => spanB (fun B => test 1 x y A B t) 0 3) 0 3))

abbrev Task := Nat × Nat × Nat

def run (u : Task) : Bool :=
  spanB (fun y => decide (u.1 / 128 < y) || check (u.1 / 128) y u.2.1 u.2.2)
    (4*(u.1 % 128)) 4

end CubesEleven.Scan
