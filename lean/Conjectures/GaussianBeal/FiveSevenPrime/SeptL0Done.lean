import Conjectures.GaussianBeal.FiveSevenPrime.SeptL0G0
import Conjectures.GaussianBeal.FiveSevenPrime.SeptL0G1
import Conjectures.GaussianBeal.FiveSevenPrime.SeptL0G2
import Conjectures.GaussianBeal.FiveSevenPrime.SeptL0G3
namespace Sept.L0
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gs := grid0 ++ grid1 ++ grid2 ++ grid3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ok : gs.all (valid bs) = true := by
  simp only [gs,List.all_append,ok0,ok1,ok2,ok3,Bool.and_true]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem other : spanB (checked bs gs) 8 80 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x2 : square bs gs 7 78 2 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x8 : square bs gs 7 78 8 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x14 : square bs gs 7 78 14 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x20 : square bs gs 7 78 20 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x26 : square bs gs 7 78 26 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x32 : square bs gs 7 78 32 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x38 : square bs gs 7 78 38 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x44 : square bs gs 7 78 44 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x50 : square bs gs 7 78 50 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x56 : square bs gs 7 78 56 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x62 : square bs gs 7 78 62 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x68 : square bs gs 7 78 68 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x74 : square bs gs 7 78 74 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x80 : square bs gs 7 78 80 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x86 : square bs gs 7 78 86 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x92 : square bs gs 7 78 92 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x98 : square bs gs 7 78 98 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x104 : square bs gs 7 78 104 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x110 : square bs gs 7 78 110 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x116 : square bs gs 7 78 116 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x122 : square bs gs 7 78 122 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x128 : square bs gs 7 78 128 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x134 : square bs gs 7 78 134 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x140 : square bs gs 7 78 140 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x146 : square bs gs 7 78 146 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x152 : square bs gs 7 78 152 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x158 : square bs gs 7 78 158 1 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem seven : checked bs gs 7 = true := by
  unfold checked
  dsimp only
  rw [Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  refine ⟨by decide, ?_⟩
  change square bs gs 7 78 2 157 = true
  unfold square
  have p14 := glue (l:=2) (a:=6) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) x2 x8
  have p20 := glue (l:=2) (a:=12) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p14 x14
  have p26 := glue (l:=2) (a:=18) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p20 x20
  have p32 := glue (l:=2) (a:=24) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p26 x26
  have p38 := glue (l:=2) (a:=30) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p32 x32
  have p44 := glue (l:=2) (a:=36) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p38 x38
  have p50 := glue (l:=2) (a:=42) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p44 x44
  have p56 := glue (l:=2) (a:=48) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p50 x50
  have p62 := glue (l:=2) (a:=54) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p56 x56
  have p68 := glue (l:=2) (a:=60) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p62 x62
  have p74 := glue (l:=2) (a:=66) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p68 x68
  have p80 := glue (l:=2) (a:=72) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p74 x74
  have p86 := glue (l:=2) (a:=78) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p80 x80
  have p92 := glue (l:=2) (a:=84) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p86 x86
  have p98 := glue (l:=2) (a:=90) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p92 x92
  have p104 := glue (l:=2) (a:=96) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p98 x98
  have p110 := glue (l:=2) (a:=102) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p104 x104
  have p116 := glue (l:=2) (a:=108) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p110 x110
  have p122 := glue (l:=2) (a:=114) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p116 x116
  have p128 := glue (l:=2) (a:=120) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p122 x122
  have p134 := glue (l:=2) (a:=126) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p128 x128
  have p140 := glue (l:=2) (a:=132) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p134 x134
  have p146 := glue (l:=2) (a:=138) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p140 x140
  have p152 := glue (l:=2) (a:=144) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p146 x146
  have p158 := glue (l:=2) (a:=150) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p152 x152
  have p159 := glue (l:=2) (a:=156) (b:=1) (f:=fun x => spanB (examine bs gs 7 x) 2 157) p158 x158
  exact p159
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem safe : Safe bs := by
  apply certified ok
  intro n hn
  by_cases lt : n < 7
  · simp [checked,eligible,show ¬7 ≤ n by omega]
  by_cases eq : n = 7
  · exact eq.symm ▸ seven
  exact readSpan other (by omega) (by omega)
end Sept.L0
