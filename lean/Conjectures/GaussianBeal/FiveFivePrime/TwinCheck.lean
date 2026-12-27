import Conjectures.GaussianBeal.FiveFivePrime.TwinMatrix0
import Conjectures.GaussianBeal.FiveFivePrime.TwinMatrix1
import Conjectures.GaussianBeal.FiveFivePrime.TwinMatrix2
namespace Twin.Tri

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gs := [gate0,gate1,gate2,gate3,gate4,gate5,gate6,gate7]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem okAll : gs.all valid = true := by
  simp only [gs,List.all_cons,List.all_nil,gateOK0,gateOK1,gateOK2,gateOK3,gateOK4,gateOK5,gateOK6,gateOK7,Bool.and_true]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear0 : block0.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear1 : block1.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear2 : block2.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear3 : block3.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear4 : block4.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear5 : block5.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear6 : block6.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear7 : block7.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear8 : block8.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear9 : block9.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear10 : block10.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear11 : block11.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear12 : block12.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear13 : block13.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear14 : block14.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear15 : block15.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear16 : block16.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear17 : block17.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear18 : block18.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear19 : block19.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear20 : block20.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear21 : block21.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear22 : block22.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear23 : block23.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear24 : block24.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear25 : block25.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear26 : block26.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear27 : block27.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear28 : block28.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear29 : block29.all (clearLine gs) = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem clear30 : block30.all (clearLine gs) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem verified : pool.all (clearLine gs) = true := by
  simp only [pool,blocks,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,clear11,clear12,clear13,clear14,clear15,clear16,clear17,clear18,clear19,clear20,clear21,clear22,clear23,clear24,clear25,clear26,clear27,clear28,clear29,clear30,Bool.and_true]

end Twin.Tri
