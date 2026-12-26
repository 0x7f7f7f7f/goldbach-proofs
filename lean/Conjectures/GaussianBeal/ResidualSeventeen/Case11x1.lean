import Conjectures.GaussianBeal.ResidualSeventeen.Packed

namespace G34.Case11x1

def table : List Gate :=
  [⟨241, 64, 7, 442389202230508655600634048046288629395746363592416770289804168370061312⟩,
   ⟨61, 11, 9, 1752474268973154392⟩,
   ⟨181, 19, 8, 3183150622141695949739475565360435169587541700151297⟩,
   ⟨181, 162, 8, 964147163972607382523551841860551337029334153500308649⟩,
   ⟨313, 25, 7, 1071553353427070247167570709435702360398116342089225864733900228213687068686864925969627537697⟩,
   ⟨313, 288, 7, 8660470421693034830146671799096668746626559985639229126039354620735333727022114646550731669512⟩,
   ⟨277, 60, 7, 13474422829359273828591766794007018496382770460720895799692822939902369790735033922⟩,
   ⟨277, 217, 7, 125374992849667647016959584568865733168769333058878011141701795458339137911910514440⟩,
   ⟨229, 107, 7, 580096510555541393949496733964895051364352704517047559318204113359498⟩,
   ⟨229, 122, 7, 7459583637595488855558793386108152852975434018669442400042455439056⟩,
   ⟨193, 81, 8, 1582720688515721643227504134438648562457355714555187072014⟩,
   ⟨193, 112, 8, 6280645635734246272703049821441382404311180190876548881068⟩,
   ⟨157, 28, 8, 62085677646881079212706577339780810323523809799⟩,
   ⟨157, 129, 8, 11646630217080461157990919617943658361929604244⟩,
   ⟨109, 33, 8, 179145523669573597535401557533704⟩,
   ⟨109, 76, 8, 46933154005087037193667078863360⟩,
   ⟨97, 22, 9, 79315319644837829467618476325⟩,
   ⟨97, 75, 9, 22418490548846215025273080376⟩,
   ⟨73, 27, 9, 8339802586311690293848⟩,
   ⟨73, 46, 9, 4429236336294633690828⟩,
   ⟨61, 50, 9, 1455791217086302987⟩]

def targets : List (Nat × Nat) := []

set_option maxHeartbeats 12000000 in
theorem admissible : table.all (approved 11 1 17) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem rows0to104 {j : Nat} (hl : 0 ≤ j) (hu : j < 104) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 0 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows104to208 {j : Nat} (hl : 104 ≤ j) (hu : j < 208) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 104 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows0to208 {j : Nat} (hl : 0 ≤ j) (hu : j < 208) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 104 with h|h
  · exact rows0to104 hl h
  · exact rows104to208 h hu

set_option maxHeartbeats 8000000 in
theorem rows208to312 {j : Nat} (hl : 208 ≤ j) (hu : j < 312) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 208 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows312to416 {j : Nat} (hl : 312 ≤ j) (hu : j < 416) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 312 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows208to416 {j : Nat} (hl : 208 ≤ j) (hu : j < 416) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 312 with h|h
  · exact rows208to312 hl h
  · exact rows312to416 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to416 {j : Nat} (hl : 0 ≤ j) (hu : j < 416) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 208 with h|h
  · exact rows0to208 hl h
  · exact rows208to416 h hu

set_option maxHeartbeats 8000000 in
theorem rows416to520 {j : Nat} (hl : 416 ≤ j) (hu : j < 520) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 416 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows520to624 {j : Nat} (hl : 520 ≤ j) (hu : j < 624) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 520 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows416to624 {j : Nat} (hl : 416 ≤ j) (hu : j < 624) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 520 with h|h
  · exact rows416to520 hl h
  · exact rows520to624 h hu

set_option maxHeartbeats 8000000 in
theorem rows624to728 {j : Nat} (hl : 624 ≤ j) (hu : j < 728) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 624 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows728to832 {j : Nat} (hl : 728 ≤ j) (hu : j < 832) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 728 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows624to832 {j : Nat} (hl : 624 ≤ j) (hu : j < 832) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 728 with h|h
  · exact rows624to728 hl h
  · exact rows728to832 h hu

set_option maxHeartbeats 8000000 in
theorem rows416to832 {j : Nat} (hl : 416 ≤ j) (hu : j < 832) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 624 with h|h
  · exact rows416to624 hl h
  · exact rows624to832 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to832 {j : Nat} (hl : 0 ≤ j) (hu : j < 832) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 416 with h|h
  · exact rows0to416 hl h
  · exact rows416to832 h hu

set_option maxHeartbeats 8000000 in
theorem rows832to936 {j : Nat} (hl : 832 ≤ j) (hu : j < 936) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 832 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows936to1040 {j : Nat} (hl : 936 ≤ j) (hu : j < 1040) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 936 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows832to1040 {j : Nat} (hl : 832 ≤ j) (hu : j < 1040) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 936 with h|h
  · exact rows832to936 hl h
  · exact rows936to1040 h hu

set_option maxHeartbeats 8000000 in
theorem rows1040to1144 {j : Nat} (hl : 1040 ≤ j) (hu : j < 1144) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 1040 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1144to1248 {j : Nat} (hl : 1144 ≤ j) (hu : j < 1248) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 1144 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1040to1248 {j : Nat} (hl : 1040 ≤ j) (hu : j < 1248) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 1144 with h|h
  · exact rows1040to1144 hl h
  · exact rows1144to1248 h hu

set_option maxHeartbeats 8000000 in
theorem rows832to1248 {j : Nat} (hl : 832 ≤ j) (hu : j < 1248) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 1040 with h|h
  · exact rows832to1040 hl h
  · exact rows1040to1248 h hu

set_option maxHeartbeats 8000000 in
theorem rows1248to1352 {j : Nat} (hl : 1248 ≤ j) (hu : j < 1352) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 1248 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1352to1456 {j : Nat} (hl : 1352 ≤ j) (hu : j < 1456) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 1352 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1248to1456 {j : Nat} (hl : 1248 ≤ j) (hu : j < 1456) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 1352 with h|h
  · exact rows1248to1352 hl h
  · exact rows1352to1456 h hu

set_option maxHeartbeats 8000000 in
theorem rows1456to1560 {j : Nat} (hl : 1456 ≤ j) (hu : j < 1560) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 1456 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1560to1664 {j : Nat} (hl : 1560 ≤ j) (hu : j < 1664) : checked table targets j = true := by
  exact readSpan (show spanB (checked table targets) 1560 104 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1456to1664 {j : Nat} (hl : 1456 ≤ j) (hu : j < 1664) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 1560 with h|h
  · exact rows1456to1560 hl h
  · exact rows1560to1664 h hu

set_option maxHeartbeats 8000000 in
theorem rows1248to1664 {j : Nat} (hl : 1248 ≤ j) (hu : j < 1664) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 1456 with h|h
  · exact rows1248to1456 hl h
  · exact rows1456to1664 h hu

set_option maxHeartbeats 8000000 in
theorem rows832to1664 {j : Nat} (hl : 832 ≤ j) (hu : j < 1664) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 1248 with h|h
  · exact rows832to1248 hl h
  · exact rows1248to1664 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to1664 {j : Nat} (hl : 0 ≤ j) (hu : j < 1664) : checked table targets j = true := by
  rcases Nat.lt_or_ge j 832 with h|h
  · exact rows0to832 hl h
  · exact rows832to1664 h hu

theorem done : Classified 11 1 17 [] :=
  packCert table admissible (fun j hj => rows0to1664 (Nat.zero_le j) hj)

end G34.Case11x1
