import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYFast

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

def sySpec_5 : SYSpec :=
  ⟨5,4,1,1,4,7,5,4,33,6,1,251588,0,0,0,0,0,0,
   0x203010000,
   0x8000c0004000000000,
   0x203010000,
   0x8000000000000000800000000000000080000000000000008000000000000000,
   0x1000000000000000100000000000000010000000000000001⟩
def syWins_5 : List SYWinSpec := [
  ⟨4, 1, 0, 22664, 198592, 15, 0, 28798, 11, 34244, 6⟩,
  ⟨2, 1, 11332, 22852, 223122, 14, 5666, 57392, 12, 59832, 7⟩,
  ⟨1, 1, 11426, 18162, 237179, 14, 11426, 92875, 40, 104551, 3⟩
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem syFastOk_5 :
    checkSYSingleMultiFast sySpec_5 syW10 syW11 syW12 syW50 syW51 syW52 syWins_5 = true := by
  decide +kernel

def sySpecOk_5Box : PLift (sySpecOk sySpec_5 = true) :=
  ⟨(sySingleMulti_sound syFastOk_5).1⟩

def syOk_5Box : PLift (checkSYMultiF sySpec_5 syW10 syW11 syW12 syW50 syW51 syW52 syWins_5 = true) :=
  ⟨(sySingleMulti_sound syFastOk_5).2⟩

end

end Conjectures.Goldbach.BmorPsiPerQSmall
