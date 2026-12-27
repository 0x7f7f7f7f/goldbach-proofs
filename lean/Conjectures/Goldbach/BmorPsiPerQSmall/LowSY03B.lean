import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYFast

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

def sySpec_3B : SYSpec :=
  ⟨3,2,1,1,2,3,3,0,33,6,1,251588,0,0,0,0,0,0,
   0x10000,
   0x4000000000,
   0x10000,
   0x80000000000000008000000000000000,
   0x10000000000000001⟩
def syWins_3B : List SYWinSpec := [
  ⟨8, 1, 63760, 91408, 229484, 13, 7970, 111311, 28, 146243, 2⟩,
  ⟨4, 1, 45704, 72648, 237179, 14, 11426, 150609, 18, 202630, 2⟩
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem syFastOk_3B :
    checkSYSingleMultiFast sySpec_3B syW10 syW11 syW12 syW50 syW51 syW52 syWins_3B = true := by
  decide +kernel

def sySpecOk_3BBox : PLift (sySpecOk sySpec_3B = true) :=
  ⟨(sySingleMulti_sound syFastOk_3B).1⟩

def syOk_3BBox : PLift (checkSYMultiF sySpec_3B syW10 syW11 syW12 syW50 syW51 syW52 syWins_3B = true) :=
  ⟨(sySingleMulti_sound syFastOk_3B).2⟩

end

end Conjectures.Goldbach.BmorPsiPerQSmall
