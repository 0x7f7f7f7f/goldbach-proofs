import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYFast

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

def sySpec_4A : SYSpec :=
  ⟨4,2,1,1,2,3,4,2,32,5,1,503176,0,0,0,0,0,0,
   0x1000000,
   0x40000000000000,
   0x1000000,
   0x80000000000000008000000000000000,
   0x10000000000000001⟩
def syWins_4A : List SYWinSpec := [
  ⟨16, 1, 0, 35360, 397186, 15, 0, 35180, 8, 46927, 0⟩,
  ⟨8, 1, 17680, 45328, 420834, 15, 2210, 43902, 16, 81095, 0⟩,
  ⟨4, 1, 22664, 31880, 446247, 14, 5666, 77178, 13, 93891, 0⟩
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem syFastOk_4A :
    checkSYSingleMultiFast sySpec_4A syW10 (Nat.land syW11 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 syW50 (Nat.land syW51 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 syWins_4A = true := by
  decide +kernel

def sySpecOk_4ABox : PLift (sySpecOk sySpec_4A = true) :=
  ⟨(sySingleMulti_sound syFastOk_4A).1⟩

def syOk_4ABox : PLift (checkSYMultiF sySpec_4A syW10 (Nat.land syW11 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 syW50 (Nat.land syW51 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 syWins_4A = true) :=
  ⟨(sySingleMulti_sound syFastOk_4A).2⟩

end

end Conjectures.Goldbach.BmorPsiPerQSmall
