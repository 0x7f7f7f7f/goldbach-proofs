import Conjectures.GaussianBeal.ResidualSeventeen.Packed

namespace G34.Case4x4

def table : List Gate :=
  [⟨313, 25, 7, 1251098403170233719894725070668619773116881549129625229693638837474703308697999923670436420616⟩,
   ⟨313, 288, 7, 6480641045876070014345866944170837231391753778654708492519618714698693946669869984534509414728⟩,
   ⟨277, 60, 7, 30607554648892130113253564952812454772266075988604097813961560921440671942083698293⟩,
   ⟨277, 217, 7, 36531046318309781672119653356582091407282843890595130626681251083852527590132826945⟩,
   ⟨229, 107, 7, 273635954532355648089272093681459069884666147462217535174097334735985⟩,
   ⟨229, 122, 7, 328971358110649704027562254793890604893086217299054271344527064498197⟩,
   ⟨193, 81, 8, 934783089796685111699066986098068663117160417669419140168⟩,
   ⟨193, 112, 8, 1823685852980184039282742025068184944608593948897349656592⟩,
   ⟨157, 28, 8, 171365647387128615516524860307622982867351198097⟩,
   ⟨157, 129, 8, 21766796057116226870033928946267383021224100441⟩,
   ⟨109, 33, 8, 20158884132999307469591362609249⟩,
   ⟨109, 76, 8, 203040119791100419818609037750665⟩,
   ⟨97, 22, 9, 61987166462953948351398789252⟩,
   ⟨97, 75, 9, 2482094992818802343865876802⟩,
   ⟨73, 27, 9, 3551635395061923993860⟩,
   ⟨73, 46, 9, 907479021627943821580⟩,
   ⟨37, 6, 10, 46006609920⟩,
   ⟨37, 31, 10, 112495597832⟩,
   ⟨13, 5, 12, 6468⟩,
   ⟨13, 8, 12, 5672⟩,
   ⟨181, 19, 8, 246246025593207103913848564552318578873979138553772842⟩]

def targets : List (Nat × Nat) := [(13051,13051), (13563,13563)]

set_option maxHeartbeats 12000000 in
theorem admissible : table.all (approved 4 4 17) = true := by decide +kernel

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

theorem done : Classified 4 4 17 [(13051,13051), (13563,13563)] :=
  packCert table admissible (fun j hj => rows0to1664 (Nat.zero_le j) hj)

end G34.Case4x4
