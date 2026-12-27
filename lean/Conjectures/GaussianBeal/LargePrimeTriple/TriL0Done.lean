import Conjectures.GaussianBeal.LargePrimeTriple.TriL0G0
import Conjectures.GaussianBeal.LargePrimeTriple.TriL0G1
import Conjectures.GaussianBeal.LargePrimeTriple.TriL0G2
import Conjectures.GaussianBeal.LargePrimeTriple.TriL0G3
namespace Tri.L0
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gs := grid0 ++ grid1 ++ grid2 ++ grid3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ok : gs.all (valid bs) = true := by
  simp only [gs,List.all_append,ok0,ok1,ok2,ok3,Bool.and_true]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem other : spanB (checked bs gs) 8 69 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x35 : square bs gs 7 45 35 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x41 : square bs gs 7 45 41 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x47 : square bs gs 7 45 47 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x53 : square bs gs 7 45 53 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x59 : square bs gs 7 45 59 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x65 : square bs gs 7 45 65 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x71 : square bs gs 7 45 71 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x77 : square bs gs 7 45 77 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x83 : square bs gs 7 45 83 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x89 : square bs gs 7 45 89 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x95 : square bs gs 7 45 95 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x101 : square bs gs 7 45 101 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x107 : square bs gs 7 45 107 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x113 : square bs gs 7 45 113 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x119 : square bs gs 7 45 119 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem x125 : square bs gs 7 45 125 1 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem seven : checked bs gs 7 = true := by
  unfold checked
  dsimp only
  rw [Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  refine ⟨by decide, ?_⟩
  change square bs gs 7 45 35 91 = true
  unfold square
  have p47 := glue (l:=35) (a:=6) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) x35 x41
  have p53 := glue (l:=35) (a:=12) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p47 x47
  have p59 := glue (l:=35) (a:=18) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p53 x53
  have p65 := glue (l:=35) (a:=24) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p59 x59
  have p71 := glue (l:=35) (a:=30) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p65 x65
  have p77 := glue (l:=35) (a:=36) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p71 x71
  have p83 := glue (l:=35) (a:=42) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p77 x77
  have p89 := glue (l:=35) (a:=48) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p83 x83
  have p95 := glue (l:=35) (a:=54) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p89 x89
  have p101 := glue (l:=35) (a:=60) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p95 x95
  have p107 := glue (l:=35) (a:=66) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p101 x101
  have p113 := glue (l:=35) (a:=72) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p107 x107
  have p119 := glue (l:=35) (a:=78) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p113 x113
  have p125 := glue (l:=35) (a:=84) (b:=6) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p119 x119
  have p126 := glue (l:=35) (a:=90) (b:=1) (f:=fun x => spanB (examine bs gs 7 x) 35 91) p125 x125
  exact p126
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
end Tri.L0
