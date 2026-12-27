import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYFast

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

def sySpec_4B : SYSpec :=
  ⟨4,2,1,1,2,3,4,2,33,6,1,251588,0,0,0,0,0,0,
   0x1000000,
   0x40000000000000,
   0x1000000,
   0x80000000000000008000000000000000,
   0x10000000000000001⟩
def syWins_4B : List SYWinSpec := [
  ⟨8, 1, 63760, 91408, 229484, 13, 7970, 120741, 28, 136686, 9⟩,
  ⟨4, 1, 45704, 72648, 237179, 14, 11426, 155893, 15, 191714, 4⟩
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem syFastOk_4B :
    checkSYSingleMultiFast sySpec_4B syW10 syW11 syW12 syW50 syW51 syW52 syWins_4B = true := by
  decide +kernel

def sySpecOk_4BBox : PLift (sySpecOk sySpec_4B = true) :=
  ⟨(sySingleMulti_sound syFastOk_4B).1⟩

def syOk_4BBox : PLift (checkSYMultiF sySpec_4B syW10 syW11 syW12 syW50 syW51 syW52 syWins_4B = true) :=
  ⟨(sySingleMulti_sound syFastOk_4B).2⟩

end

end Conjectures.Goldbach.BmorPsiPerQSmall
