import Conjectures.GaussianBeal.ResidualSeventeen.Packed

namespace G34.Case4x1

def table : List Gate :=
  [⟨61, 11, 9, 298751078958105122⟩,
   ⟨181, 162, 8, 414319820551454278409494391636969083190307394575733300⟩,
   ⟨241, 64, 7, 181947519790470392061957960367971409942625170800562753003134082730975888⟩,
   ⟨313, 25, 7, 10797449567100414627828838351282926651058713969158816812558875842195049575078833689479271690336⟩,
   ⟨313, 288, 7, 2608442535475277527019494540912653092519934253255663117727240505364550025952703814839261865022⟩,
   ⟨277, 60, 7, 111162365131510264616983450362959430636963281734829988394292043846943815381400437329⟩,
   ⟨277, 217, 7, 76498320502168422148428215041750091986041852032805263452737006754483719021269920⟩,
   ⟨229, 107, 7, 547842017242601622325865660540999152068922918111747105829007284144234⟩,
   ⟨229, 122, 7, 505514838631721866616917939228302364803850549942535269281768445968394⟩,
   ⟨193, 81, 8, 151393844935268358995283470807033075396559343646140533040⟩,
   ⟨193, 112, 8, 7949294010574167536357582301273723965318008118465440552760⟩,
   ⟨157, 28, 8, 21199671787134511890660792121362349910261309507⟩,
   ⟨157, 129, 8, 124661799055870817995557045583525344538945436306⟩,
   ⟨109, 33, 8, 187874816465361356768785197302114⟩,
   ⟨109, 76, 8, 123608119730747906220096810254536⟩,
   ⟨97, 22, 9, 20440678486120149003908060548⟩,
   ⟨97, 75, 9, 1551065606736047658585067855⟩,
   ⟨73, 27, 9, 3579957647053561934384⟩,
   ⟨73, 46, 9, 609089407597419709724⟩,
   ⟨37, 6, 10, 99053997589⟩,
   ⟨37, 31, 10, 38836324496⟩]

def targets : List (Nat × Nat) := []

set_option maxHeartbeats 12000000 in
theorem admissible : table.all (approved 4 1 17) = true := by decide +kernel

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

theorem done : Classified 4 1 17 [] :=
  packCert table admissible (fun j hj => rows0to1664 (Nat.zero_le j) hj)

end G34.Case4x1
