import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYFast

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

def sySpec_8 : SYSpec :=
  ⟨8,4,1,2,2,9,4,2,33,6,1,251588,0,0,0,0,0,0,
   0x100030004000000,
   0x40000000c000000100000000000000,
   0x100020003000000,
   0x8000000000000000800000000000000080000000000000008000000000000000,
   0x1000000000000000100000000000000010000000000000001⟩
def syWins_8 : List SYWinSpec := [
  ⟨8, 1, 0, 8464, 198592, 13, 0, 35546, 11, 40231, 0⟩,
  ⟨4, 1, 4232, 22664, 204785, 15, 1058, 30861, 40, 36833, 8⟩,
  ⟨2, 1, 11332, 22852, 223122, 14, 5666, 68487, 8, 78588, 1⟩,
  ⟨1, 1, 11426, 18162, 237179, 14, 11426, 81144, 14, 123907, 0⟩
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem syFastOk_8 :
    checkSYSingleMultiFast sySpec_8 syW10 syW11 syW12 syW50 syW51 syW52 syWins_8 = true := by
  decide +kernel

def sySpecOk_8Box : PLift (sySpecOk sySpec_8 = true) :=
  ⟨(sySingleMulti_sound syFastOk_8).1⟩

def syOk_8Box : PLift (checkSYMultiF sySpec_8 syW10 syW11 syW12 syW50 syW51 syW52 syWins_8 = true) :=
  ⟨(sySingleMulti_sound syFastOk_8).2⟩

end

end Conjectures.Goldbach.BmorPsiPerQSmall
