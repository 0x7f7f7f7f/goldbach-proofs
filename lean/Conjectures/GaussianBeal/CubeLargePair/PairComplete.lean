import Conjectures.GaussianBeal.CubeLargePair.PairScan
namespace Dual

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done0 : spanB checked 0 12 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done1 : spanB checked 12 2 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done2 : spanB checked 14 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done3 : spanB checked 18 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done4 : spanB checked 24 21 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done5 : spanB checked 45 35 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done6 : spanB checked 80 55 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem complete {n : Nat} (hn : n < 135) : checked n = true := by
  by_cases h0 : n < 12
  · exact readSpan done0 (by omega) (by omega)
  by_cases h1 : n < 14
  · exact readSpan done1 (by omega) (by omega)
  by_cases h2 : n < 18
  · exact readSpan done2 (by omega) (by omega)
  by_cases h3 : n < 24
  · exact readSpan done3 (by omega) (by omega)
  by_cases h4 : n < 45
  · exact readSpan done4 (by omega) (by omega)
  by_cases h5 : n < 80
  · exact readSpan done5 (by omega) (by omega)
  exact readSpan done6 (by omega) (by omega)

end Dual
