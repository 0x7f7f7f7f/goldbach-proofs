import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYFast

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

def sySpec_12 : SYSpec :=
  ⟨12,4,1,2,2,9,4,0,33,6,1,251588,0,0,0,0,0,0,
   0x40000000100030000000000,
   0x1000000000000000040000000c000000000000000000000,
   0x30000000100020000000000,
   0x8000000000000000800000000000000080000000000000008000000000000000,
   0x1000000000000000100000000000000010000000000000001⟩
def syWins_12 : List SYWinSpec := [
  ⟨4, 1, 0, 22664, 198592, 15, 0, 27502, 20, 31345, 10⟩,
  ⟨2, 1, 11332, 22852, 223122, 14, 5666, 57433, 14, 73368, 3⟩,
  ⟨1, 1, 11426, 18162, 237179, 14, 11426, 78668, 14, 126973, 0⟩
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem syFastOk_12 :
    checkSYSingleMultiFast sySpec_12 syW10 syW11 syW12 syW50 syW51 syW52 syWins_12 = true := by
  decide +kernel

def sySpecOk_12Box : PLift (sySpecOk sySpec_12 = true) :=
  ⟨(sySingleMulti_sound syFastOk_12).1⟩

def syOk_12Box : PLift (checkSYMultiF sySpec_12 syW10 syW11 syW12 syW50 syW51 syW52 syWins_12 = true) :=
  ⟨(sySingleMulti_sound syFastOk_12).2⟩

end

end Conjectures.Goldbach.BmorPsiPerQSmall
