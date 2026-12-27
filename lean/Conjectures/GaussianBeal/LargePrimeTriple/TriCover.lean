import Conjectures.GaussianBeal.LargePrimeTriple.TriL0
import Conjectures.GaussianBeal.LargePrimeTriple.TriL1
namespace Tri

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def groups := [L0.bs,L1.bs]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def covers (m : Nat) :=
  !eligible m || spanB (fun x => spanB (fun y =>
    let v := x*x+y*y
    decide (v < 2) || decide (2^77 ≤ v^m) ||
      groups.any (fun s => (flags m s).testBit (80*x+y))) 0 (x+1)) 0 80

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def enough (n : Nat) :=
  !eligible n || (decide (radius n ≤ 80) && decide (2^77 ≤ (radius n+1)^(2*n)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem coversAll : spanB covers 0 77 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem complete : spanB enough 0 77 = true := by decide +kernel
end Tri
