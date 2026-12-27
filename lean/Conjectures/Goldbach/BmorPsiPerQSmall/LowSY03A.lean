import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYSieve

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

def sySpec_3A : SYSpec :=
  ⟨3,2,1,1,2,3,3,0,32,5,1,503176,0,0,0,0,0,0,
   0x10000,
   0x4000000000,
   0x10000,
   0x80000000000000008000000000000000,
   0x10000000000000001⟩
def syWins_3A : List SYWinSpec := [
  ⟨16, 1, 0, 35360, 397186, 15, 0, 32063, 16, 35619, 7⟩,
  ⟨8, 1, 17680, 45328, 420834, 15, 2210, 44120, 20, 63180, 5⟩,
  ⟨4, 1, 22664, 31880, 446247, 14, 5666, 73912, 6, 81792, 0⟩
]
set_option maxRecDepth 65536 in
def sySpecOk_3ABox : PLift (sySpecOk sySpec_3A = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def syOk_3ABox : PLift (checkSYMultiF sySpec_3A syW10 (Nat.land syW11 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 syW50 (Nat.land syW51 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 syWins_3A = true) := ⟨by decide +kernel⟩

end

end Conjectures.Goldbach.BmorPsiPerQSmall
