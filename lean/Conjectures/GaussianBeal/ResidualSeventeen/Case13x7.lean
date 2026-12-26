import Conjectures.GaussianBeal.ResidualSeventeen.Packed

namespace G34.Case13x7

def table : List Gate :=
  [⟨181, 162, 8, 629942441599400733289910077188632575567708579203987224⟩,
   ⟨241, 177, 7, 891943094544448500247480753352237561349881027681020028247847543886581763⟩,
   ⟨313, 25, 7, 15784174214244581413157516144548973584721501525695626582565782035577439599150333485422043311249⟩,
   ⟨313, 288, 7, 5235409923724094000532294240242491619336915100714595862531522960336115056084371689113708415107⟩,
   ⟨277, 60, 7, 60738053463044419380453420629964696881871824277780170530863480582148692025545564450⟩,
   ⟨277, 217, 7, 80203712901822521819772930411584667199242930513094376522628948878534782898829132088⟩,
   ⟨229, 107, 7, 695087519474218929574257656525004755293214947201027745232517856543634⟩,
   ⟨229, 122, 7, 109722965197672814494876105248131978612574393268530581895848994686144⟩,
   ⟨193, 81, 8, 3960312188184808484958376995345268527532291179759804664067⟩,
   ⟨193, 112, 8, 6669732477125460657635336568179160969193887575923140611746⟩,
   ⟨157, 28, 8, 102851521791614191776200667606446033834162332944⟩,
   ⟨157, 129, 8, 99468219733387531960228347034070811285299724352⟩,
   ⟨109, 33, 8, 174959542040213265832536644378660⟩,
   ⟨109, 76, 8, 529894126590076699003748065411351⟩,
   ⟨97, 22, 9, 32090653283933203044476453891⟩,
   ⟨97, 75, 9, 119229484815911279796104505620⟩,
   ⟨73, 27, 9, 5710465953238689752233⟩,
   ⟨73, 46, 9, 1372442859284095565859⟩,
   ⟨37, 6, 10, 29356015634⟩,
   ⟨37, 31, 10, 10742514593⟩,
   ⟨13, 5, 12, 1984⟩]

def targets : List (Nat × Nat) := []

set_option maxHeartbeats 12000000 in
theorem admissible : table.all (approved 13 7 17) = true := by decide +kernel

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

theorem done : Classified 13 7 17 [] :=
  packCert table admissible (fun j hj => rows0to1664 (Nat.zero_le j) hj)

end G34.Case13x7
