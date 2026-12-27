import Conjectures.GaussianBeal.FourthSum.SieveBase

namespace G4S.Scan

def gates : List Gate := [
  ⟨5,2,3,6,54⟩,
  ⟨5,3,4,6,54⟩,
  ⟨13,5,3,4,21⟩,
  ⟨13,8,11,4,21⟩,
  ⟨17,4,5,4,16⟩,
  ⟨17,13,14,4,16⟩,
  ⟨29,12,10,3,10⟩,
  ⟨29,17,25,3,10⟩,
  ⟨37,6,4,3,8⟩,
  ⟨37,31,13,3,8⟩,
  ⟨41,9,21,3,7⟩,
  ⟨41,32,16,3,7⟩,
  ⟨53,23,51,2,6⟩,
  ⟨53,30,46,2,6⟩,
  ⟨61,11,29,2,5⟩,
  ⟨61,50,47,2,5⟩,
  ⟨73,27,57,2,4⟩,
  ⟨73,46,67,2,4⟩,
  ⟨89,34,86,1,4⟩,
  ⟨89,55,13,1,4⟩]


theorem gatesOK : gates.all GateOK = true := by decide +kernel

def extra (x y : Nat) : Nat :=
  (1 <<< ((84+y)*480+100+(84+x))) ||| (1 <<< ((84-y)*480+100+(84-x)))

def test (r x y packed : Nat) : Bool :=
  (sieveN r x y gates ((packed >>> (5*y)) % 32) ||| extra x y) == extra x y

def check (r x y s : Nat) : Bool :=
  decide (2^64 ≤ (x*x+y*y)^r) || !( (x*x+y*y) % 2 == 1 ) || test r x y s

abbrev Task := Nat × Nat

def run (u : Task) : Bool :=
  spanB (fun y => check (u.1 / 85) (u.1 % 85) y u.2) 0 (u.1 % 85 + 1)

end G4S.Scan
