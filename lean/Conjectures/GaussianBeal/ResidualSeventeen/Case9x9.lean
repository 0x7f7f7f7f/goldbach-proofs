import Conjectures.GaussianBeal.ResidualSeventeen.Packed

namespace G34.Case9x9

def table : List Gate :=
  [⟨241, 64, 7, 1700455768612999099558535380338627706863229751359101009535182885993085349⟩,
   ⟨241, 177, 7, 911900407406469960472652821794416843590819086411080515961202167746697221⟩,
   ⟨313, 25, 7, 9713701385277106789125613756653008396719485951107536008042627598443931022878027480686156607593⟩,
   ⟨313, 288, 7, 8380598070470227190357458943800608043108899992195080832284099805721241223382357895124015390739⟩,
   ⟨277, 60, 7, 45813897174653887151342117708857978967198641719740905092294538777134468311739238434⟩,
   ⟨277, 217, 7, 2134447373301120250879782066883334673271157351237390053427673471164397612360538812⟩,
   ⟨229, 107, 7, 72876724938913647482656689431985211548183666673009250906523170376866⟩,
   ⟨229, 122, 7, 27026134284436281312839819836705862092970322874016438547524907971880⟩,
   ⟨193, 81, 8, 3237021565730437736294411654008868824397020590106368291210⟩,
   ⟨193, 112, 8, 3264988233593659811793653599903177587901908548783238682672⟩,
   ⟨157, 28, 8, 1439584970372340697326680165250308280678257546⟩,
   ⟨157, 129, 8, 17737507640275085443154918531622904214325862664⟩,
   ⟨109, 33, 8, 336244874813032752188755113214258⟩,
   ⟨109, 76, 8, 71052305476728445900742673697280⟩,
   ⟨97, 22, 9, 2482094992818802343865876802⟩,
   ⟨97, 75, 9, 40869362154748009321844787276⟩,
   ⟨73, 27, 9, 2595568738776138860936⟩,
   ⟨73, 46, 9, 2704211633350644011086⟩,
   ⟨37, 6, 10, 90415661193⟩,
   ⟨37, 31, 10, 6189514833⟩,
   ⟨181, 19, 8, 2390081548926884939676421991822030962138771132126613985⟩]

def targets : List (Nat × Nat) := []

set_option maxHeartbeats 12000000 in
theorem admissible : table.all (approved 9 9 17) = true := by decide +kernel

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

theorem done : Classified 9 9 17 [] :=
  packCert table admissible (fun j hj => rows0to1664 (Nat.zero_le j) hj)

end G34.Case9x9
