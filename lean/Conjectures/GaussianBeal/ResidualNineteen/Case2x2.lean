import Conjectures.GaussianBeal.ResidualNineteen.Base

namespace G33.Case2x2

def table : List Gate :=
  [⟨181, 19, 8, 964147163972607382523551841860551337029334153500308649⟩,
   ⟨181, 162, 8, 48662501067352160436090355212018296692052883270864641⟩,
   ⟨61, 11, 9, 883277358914093651⟩,
   ⟨61, 50, 9, 2657387869636897⟩,
   ⟨241, 64, 7, 1015312230197771427511675928924624192716148904653934483805685860805382659⟩,
   ⟨241, 177, 7, 915398098260495722809476379665078807245807000887311888118013673032715345⟩,
   ⟨313, 25, 7, 11650318137885903930804322358702909521310680590608975094889473529999989564882630326199825605711⟩,
   ⟨313, 288, 7, 1120386466258896450189835728099853075271996542603737788792084665608050493308097032711871607389⟩,
   ⟨277, 60, 7, 34870527191382335975250740256461326926671513318366786308953625300270798458386190597⟩,
   ⟨277, 217, 7, 68297151476289469055406495949848402692129765259889160915840702874498720705558930483⟩,
   ⟨229, 107, 7, 603665562046586865287323198538104000606351178128883772502299194168747⟩,
   ⟨229, 122, 7, 598173817294769150589913994626835989183169840910447603827186570953307⟩,
   ⟨193, 81, 8, 2520578293332768275256483617771377409939372339336064282925⟩,
   ⟨193, 112, 8, 3139191445568182875794792503400358782743539342811933350283⟩,
   ⟨157, 28, 8, 715585660375764471200303730591360885969651361⟩,
   ⟨157, 129, 8, 40026373914453883264181223530767422951972779905⟩,
   ⟨109, 33, 8, 83670597992894213152881155074425⟩,
   ⟨109, 76, 8, 506501370916866443328265730147665⟩,
   ⟨97, 22, 9, 2359979832649184347942887687⟩,
   ⟨97, 75, 9, 133853029458955238932417910925⟩,
   ⟨73, 27, 9, 1372442859284095565859⟩]

def targets : List (Nat × Nat) := [(13307,13307)]

set_option maxHeartbeats 12000000 in
theorem admissible : table.all (allowed 2 2 19) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem rows0to415 {j : Nat} (hl : 0 ≤ j) (hu : j < 415) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 0 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows415to831 {j : Nat} (hl : 415 ≤ j) (hu : j < 831) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 415 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows0to831 {j : Nat} (hl : 0 ≤ j) (hu : j < 831) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 415 with h|h
  · exact rows0to415 hl h
  · exact rows415to831 h hu

set_option maxHeartbeats 8000000 in
theorem rows831to1247 {j : Nat} (hl : 831 ≤ j) (hu : j < 1247) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 831 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1247to1663 {j : Nat} (hl : 1247 ≤ j) (hu : j < 1663) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 1247 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows831to1663 {j : Nat} (hl : 831 ≤ j) (hu : j < 1663) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 1247 with h|h
  · exact rows831to1247 hl h
  · exact rows1247to1663 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to1663 {j : Nat} (hl : 0 ≤ j) (hu : j < 1663) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 831 with h|h
  · exact rows0to831 hl h
  · exact rows831to1663 h hu

set_option maxHeartbeats 8000000 in
theorem rows1663to2078 {j : Nat} (hl : 1663 ≤ j) (hu : j < 2078) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 1663 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows2078to2494 {j : Nat} (hl : 2078 ≤ j) (hu : j < 2494) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 2078 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows1663to2494 {j : Nat} (hl : 1663 ≤ j) (hu : j < 2494) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 2078 with h|h
  · exact rows1663to2078 hl h
  · exact rows2078to2494 h hu

set_option maxHeartbeats 8000000 in
theorem rows2494to2910 {j : Nat} (hl : 2494 ≤ j) (hu : j < 2910) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 2494 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows2910to3326 {j : Nat} (hl : 2910 ≤ j) (hu : j < 3326) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 2910 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows2494to3326 {j : Nat} (hl : 2494 ≤ j) (hu : j < 3326) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 2910 with h|h
  · exact rows2494to2910 hl h
  · exact rows2910to3326 h hu

set_option maxHeartbeats 8000000 in
theorem rows1663to3326 {j : Nat} (hl : 1663 ≤ j) (hu : j < 3326) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 2494 with h|h
  · exact rows1663to2494 hl h
  · exact rows2494to3326 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to3326 {j : Nat} (hl : 0 ≤ j) (hu : j < 3326) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 1663 with h|h
  · exact rows0to1663 hl h
  · exact rows1663to3326 h hu

set_option maxHeartbeats 8000000 in
theorem rows3326to3741 {j : Nat} (hl : 3326 ≤ j) (hu : j < 3741) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 3326 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows3741to4157 {j : Nat} (hl : 3741 ≤ j) (hu : j < 4157) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 3741 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows3326to4157 {j : Nat} (hl : 3326 ≤ j) (hu : j < 4157) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 3741 with h|h
  · exact rows3326to3741 hl h
  · exact rows3741to4157 h hu

set_option maxHeartbeats 8000000 in
theorem rows4157to4573 {j : Nat} (hl : 4157 ≤ j) (hu : j < 4573) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 4157 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows4573to4989 {j : Nat} (hl : 4573 ≤ j) (hu : j < 4989) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 4573 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows4157to4989 {j : Nat} (hl : 4157 ≤ j) (hu : j < 4989) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 4573 with h|h
  · exact rows4157to4573 hl h
  · exact rows4573to4989 h hu

set_option maxHeartbeats 8000000 in
theorem rows3326to4989 {j : Nat} (hl : 3326 ≤ j) (hu : j < 4989) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 4157 with h|h
  · exact rows3326to4157 hl h
  · exact rows4157to4989 h hu

set_option maxHeartbeats 8000000 in
theorem rows4989to5405 {j : Nat} (hl : 4989 ≤ j) (hu : j < 5405) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 4989 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows5405to5821 {j : Nat} (hl : 5405 ≤ j) (hu : j < 5821) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 5405 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows4989to5821 {j : Nat} (hl : 4989 ≤ j) (hu : j < 5821) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 5405 with h|h
  · exact rows4989to5405 hl h
  · exact rows5405to5821 h hu

set_option maxHeartbeats 8000000 in
theorem rows5821to6237 {j : Nat} (hl : 5821 ≤ j) (hu : j < 6237) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 5821 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows6237to6653 {j : Nat} (hl : 6237 ≤ j) (hu : j < 6653) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 6237 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows5821to6653 {j : Nat} (hl : 5821 ≤ j) (hu : j < 6653) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 6237 with h|h
  · exact rows5821to6237 hl h
  · exact rows6237to6653 h hu

set_option maxHeartbeats 8000000 in
theorem rows4989to6653 {j : Nat} (hl : 4989 ≤ j) (hu : j < 6653) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 5821 with h|h
  · exact rows4989to5821 hl h
  · exact rows5821to6653 h hu

set_option maxHeartbeats 8000000 in
theorem rows3326to6653 {j : Nat} (hl : 3326 ≤ j) (hu : j < 6653) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 4989 with h|h
  · exact rows3326to4989 hl h
  · exact rows4989to6653 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to6653 {j : Nat} (hl : 0 ≤ j) (hu : j < 6653) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 3326 with h|h
  · exact rows0to3326 hl h
  · exact rows3326to6653 h hu

set_option maxHeartbeats 8000000 in
theorem rows6653to7068 {j : Nat} (hl : 6653 ≤ j) (hu : j < 7068) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 6653 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows7068to7484 {j : Nat} (hl : 7068 ≤ j) (hu : j < 7484) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 7068 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows6653to7484 {j : Nat} (hl : 6653 ≤ j) (hu : j < 7484) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 7068 with h|h
  · exact rows6653to7068 hl h
  · exact rows7068to7484 h hu

set_option maxHeartbeats 8000000 in
theorem rows7484to7900 {j : Nat} (hl : 7484 ≤ j) (hu : j < 7900) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 7484 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows7900to8316 {j : Nat} (hl : 7900 ≤ j) (hu : j < 8316) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 7900 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows7484to8316 {j : Nat} (hl : 7484 ≤ j) (hu : j < 8316) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 7900 with h|h
  · exact rows7484to7900 hl h
  · exact rows7900to8316 h hu

set_option maxHeartbeats 8000000 in
theorem rows6653to8316 {j : Nat} (hl : 6653 ≤ j) (hu : j < 8316) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 7484 with h|h
  · exact rows6653to7484 hl h
  · exact rows7484to8316 h hu

set_option maxHeartbeats 8000000 in
theorem rows8316to8732 {j : Nat} (hl : 8316 ≤ j) (hu : j < 8732) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 8316 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows8732to9148 {j : Nat} (hl : 8732 ≤ j) (hu : j < 9148) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 8732 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows8316to9148 {j : Nat} (hl : 8316 ≤ j) (hu : j < 9148) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 8732 with h|h
  · exact rows8316to8732 hl h
  · exact rows8732to9148 h hu

set_option maxHeartbeats 8000000 in
theorem rows9148to9564 {j : Nat} (hl : 9148 ≤ j) (hu : j < 9564) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 9148 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows9564to9980 {j : Nat} (hl : 9564 ≤ j) (hu : j < 9980) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 9564 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows9148to9980 {j : Nat} (hl : 9148 ≤ j) (hu : j < 9980) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 9564 with h|h
  · exact rows9148to9564 hl h
  · exact rows9564to9980 h hu

set_option maxHeartbeats 8000000 in
theorem rows8316to9980 {j : Nat} (hl : 8316 ≤ j) (hu : j < 9980) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 9148 with h|h
  · exact rows8316to9148 hl h
  · exact rows9148to9980 h hu

set_option maxHeartbeats 8000000 in
theorem rows6653to9980 {j : Nat} (hl : 6653 ≤ j) (hu : j < 9980) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 8316 with h|h
  · exact rows6653to8316 hl h
  · exact rows8316to9980 h hu

set_option maxHeartbeats 8000000 in
theorem rows9980to10395 {j : Nat} (hl : 9980 ≤ j) (hu : j < 10395) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 9980 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows10395to10811 {j : Nat} (hl : 10395 ≤ j) (hu : j < 10811) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 10395 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows9980to10811 {j : Nat} (hl : 9980 ≤ j) (hu : j < 10811) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 10395 with h|h
  · exact rows9980to10395 hl h
  · exact rows10395to10811 h hu

set_option maxHeartbeats 8000000 in
theorem rows10811to11227 {j : Nat} (hl : 10811 ≤ j) (hu : j < 11227) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 10811 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows11227to11643 {j : Nat} (hl : 11227 ≤ j) (hu : j < 11643) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 11227 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows10811to11643 {j : Nat} (hl : 10811 ≤ j) (hu : j < 11643) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 11227 with h|h
  · exact rows10811to11227 hl h
  · exact rows11227to11643 h hu

set_option maxHeartbeats 8000000 in
theorem rows9980to11643 {j : Nat} (hl : 9980 ≤ j) (hu : j < 11643) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 10811 with h|h
  · exact rows9980to10811 hl h
  · exact rows10811to11643 h hu

set_option maxHeartbeats 8000000 in
theorem rows11643to12059 {j : Nat} (hl : 11643 ≤ j) (hu : j < 12059) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 11643 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows12059to12475 {j : Nat} (hl : 12059 ≤ j) (hu : j < 12475) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 12059 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows11643to12475 {j : Nat} (hl : 11643 ≤ j) (hu : j < 12475) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 12059 with h|h
  · exact rows11643to12059 hl h
  · exact rows12059to12475 h hu

set_option maxHeartbeats 8000000 in
theorem rows12475to12891 {j : Nat} (hl : 12475 ≤ j) (hu : j < 12891) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 12475 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows12891to13307 {j : Nat} (hl : 12891 ≤ j) (hu : j < 13307) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 12891 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows12475to13307 {j : Nat} (hl : 12475 ≤ j) (hu : j < 13307) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 12891 with h|h
  · exact rows12475to12891 hl h
  · exact rows12891to13307 h hu

set_option maxHeartbeats 8000000 in
theorem rows11643to13307 {j : Nat} (hl : 11643 ≤ j) (hu : j < 13307) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 12475 with h|h
  · exact rows11643to12475 hl h
  · exact rows12475to13307 h hu

set_option maxHeartbeats 8000000 in
theorem rows9980to13307 {j : Nat} (hl : 9980 ≤ j) (hu : j < 13307) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 11643 with h|h
  · exact rows9980to11643 hl h
  · exact rows11643to13307 h hu

set_option maxHeartbeats 8000000 in
theorem rows6653to13307 {j : Nat} (hl : 6653 ≤ j) (hu : j < 13307) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 9980 with h|h
  · exact rows6653to9980 hl h
  · exact rows9980to13307 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to13307 {j : Nat} (hl : 0 ≤ j) (hu : j < 13307) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 6653 with h|h
  · exact rows0to6653 hl h
  · exact rows6653to13307 h hu

set_option maxHeartbeats 8000000 in
theorem rows13307to13722 {j : Nat} (hl : 13307 ≤ j) (hu : j < 13722) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 13307 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows13722to14138 {j : Nat} (hl : 13722 ≤ j) (hu : j < 14138) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 13722 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows13307to14138 {j : Nat} (hl : 13307 ≤ j) (hu : j < 14138) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 13722 with h|h
  · exact rows13307to13722 hl h
  · exact rows13722to14138 h hu

set_option maxHeartbeats 8000000 in
theorem rows14138to14554 {j : Nat} (hl : 14138 ≤ j) (hu : j < 14554) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 14138 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows14554to14970 {j : Nat} (hl : 14554 ≤ j) (hu : j < 14970) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 14554 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows14138to14970 {j : Nat} (hl : 14138 ≤ j) (hu : j < 14970) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 14554 with h|h
  · exact rows14138to14554 hl h
  · exact rows14554to14970 h hu

set_option maxHeartbeats 8000000 in
theorem rows13307to14970 {j : Nat} (hl : 13307 ≤ j) (hu : j < 14970) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 14138 with h|h
  · exact rows13307to14138 hl h
  · exact rows14138to14970 h hu

set_option maxHeartbeats 8000000 in
theorem rows14970to15386 {j : Nat} (hl : 14970 ≤ j) (hu : j < 15386) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 14970 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows15386to15802 {j : Nat} (hl : 15386 ≤ j) (hu : j < 15802) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 15386 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows14970to15802 {j : Nat} (hl : 14970 ≤ j) (hu : j < 15802) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 15386 with h|h
  · exact rows14970to15386 hl h
  · exact rows15386to15802 h hu

set_option maxHeartbeats 8000000 in
theorem rows15802to16218 {j : Nat} (hl : 15802 ≤ j) (hu : j < 16218) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 15802 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows16218to16634 {j : Nat} (hl : 16218 ≤ j) (hu : j < 16634) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 16218 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows15802to16634 {j : Nat} (hl : 15802 ≤ j) (hu : j < 16634) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 16218 with h|h
  · exact rows15802to16218 hl h
  · exact rows16218to16634 h hu

set_option maxHeartbeats 8000000 in
theorem rows14970to16634 {j : Nat} (hl : 14970 ≤ j) (hu : j < 16634) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 15802 with h|h
  · exact rows14970to15802 hl h
  · exact rows15802to16634 h hu

set_option maxHeartbeats 8000000 in
theorem rows13307to16634 {j : Nat} (hl : 13307 ≤ j) (hu : j < 16634) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 14970 with h|h
  · exact rows13307to14970 hl h
  · exact rows14970to16634 h hu

set_option maxHeartbeats 8000000 in
theorem rows16634to17049 {j : Nat} (hl : 16634 ≤ j) (hu : j < 17049) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 16634 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows17049to17465 {j : Nat} (hl : 17049 ≤ j) (hu : j < 17465) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 17049 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows16634to17465 {j : Nat} (hl : 16634 ≤ j) (hu : j < 17465) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 17049 with h|h
  · exact rows16634to17049 hl h
  · exact rows17049to17465 h hu

set_option maxHeartbeats 8000000 in
theorem rows17465to17881 {j : Nat} (hl : 17465 ≤ j) (hu : j < 17881) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 17465 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows17881to18297 {j : Nat} (hl : 17881 ≤ j) (hu : j < 18297) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 17881 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows17465to18297 {j : Nat} (hl : 17465 ≤ j) (hu : j < 18297) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 17881 with h|h
  · exact rows17465to17881 hl h
  · exact rows17881to18297 h hu

set_option maxHeartbeats 8000000 in
theorem rows16634to18297 {j : Nat} (hl : 16634 ≤ j) (hu : j < 18297) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 17465 with h|h
  · exact rows16634to17465 hl h
  · exact rows17465to18297 h hu

set_option maxHeartbeats 8000000 in
theorem rows18297to18713 {j : Nat} (hl : 18297 ≤ j) (hu : j < 18713) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 18297 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows18713to19129 {j : Nat} (hl : 18713 ≤ j) (hu : j < 19129) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 18713 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows18297to19129 {j : Nat} (hl : 18297 ≤ j) (hu : j < 19129) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 18713 with h|h
  · exact rows18297to18713 hl h
  · exact rows18713to19129 h hu

set_option maxHeartbeats 8000000 in
theorem rows19129to19545 {j : Nat} (hl : 19129 ≤ j) (hu : j < 19545) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 19129 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows19545to19961 {j : Nat} (hl : 19545 ≤ j) (hu : j < 19961) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 19545 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows19129to19961 {j : Nat} (hl : 19129 ≤ j) (hu : j < 19961) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 19545 with h|h
  · exact rows19129to19545 hl h
  · exact rows19545to19961 h hu

set_option maxHeartbeats 8000000 in
theorem rows18297to19961 {j : Nat} (hl : 18297 ≤ j) (hu : j < 19961) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 19129 with h|h
  · exact rows18297to19129 hl h
  · exact rows19129to19961 h hu

set_option maxHeartbeats 8000000 in
theorem rows16634to19961 {j : Nat} (hl : 16634 ≤ j) (hu : j < 19961) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 18297 with h|h
  · exact rows16634to18297 hl h
  · exact rows18297to19961 h hu

set_option maxHeartbeats 8000000 in
theorem rows13307to19961 {j : Nat} (hl : 13307 ≤ j) (hu : j < 19961) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 16634 with h|h
  · exact rows13307to16634 hl h
  · exact rows16634to19961 h hu

set_option maxHeartbeats 8000000 in
theorem rows19961to20376 {j : Nat} (hl : 19961 ≤ j) (hu : j < 20376) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 19961 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows20376to20792 {j : Nat} (hl : 20376 ≤ j) (hu : j < 20792) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 20376 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows19961to20792 {j : Nat} (hl : 19961 ≤ j) (hu : j < 20792) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 20376 with h|h
  · exact rows19961to20376 hl h
  · exact rows20376to20792 h hu

set_option maxHeartbeats 8000000 in
theorem rows20792to21208 {j : Nat} (hl : 20792 ≤ j) (hu : j < 21208) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 20792 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows21208to21624 {j : Nat} (hl : 21208 ≤ j) (hu : j < 21624) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 21208 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows20792to21624 {j : Nat} (hl : 20792 ≤ j) (hu : j < 21624) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 21208 with h|h
  · exact rows20792to21208 hl h
  · exact rows21208to21624 h hu

set_option maxHeartbeats 8000000 in
theorem rows19961to21624 {j : Nat} (hl : 19961 ≤ j) (hu : j < 21624) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 20792 with h|h
  · exact rows19961to20792 hl h
  · exact rows20792to21624 h hu

set_option maxHeartbeats 8000000 in
theorem rows21624to22040 {j : Nat} (hl : 21624 ≤ j) (hu : j < 22040) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 21624 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows22040to22456 {j : Nat} (hl : 22040 ≤ j) (hu : j < 22456) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 22040 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows21624to22456 {j : Nat} (hl : 21624 ≤ j) (hu : j < 22456) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 22040 with h|h
  · exact rows21624to22040 hl h
  · exact rows22040to22456 h hu

set_option maxHeartbeats 8000000 in
theorem rows22456to22872 {j : Nat} (hl : 22456 ≤ j) (hu : j < 22872) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 22456 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows22872to23288 {j : Nat} (hl : 22872 ≤ j) (hu : j < 23288) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 22872 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows22456to23288 {j : Nat} (hl : 22456 ≤ j) (hu : j < 23288) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 22872 with h|h
  · exact rows22456to22872 hl h
  · exact rows22872to23288 h hu

set_option maxHeartbeats 8000000 in
theorem rows21624to23288 {j : Nat} (hl : 21624 ≤ j) (hu : j < 23288) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 22456 with h|h
  · exact rows21624to22456 hl h
  · exact rows22456to23288 h hu

set_option maxHeartbeats 8000000 in
theorem rows19961to23288 {j : Nat} (hl : 19961 ≤ j) (hu : j < 23288) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 21624 with h|h
  · exact rows19961to21624 hl h
  · exact rows21624to23288 h hu

set_option maxHeartbeats 8000000 in
theorem rows23288to23703 {j : Nat} (hl : 23288 ≤ j) (hu : j < 23703) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 23288 415 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows23703to24119 {j : Nat} (hl : 23703 ≤ j) (hu : j < 24119) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 23703 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows23288to24119 {j : Nat} (hl : 23288 ≤ j) (hu : j < 24119) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 23703 with h|h
  · exact rows23288to23703 hl h
  · exact rows23703to24119 h hu

set_option maxHeartbeats 8000000 in
theorem rows24119to24535 {j : Nat} (hl : 24119 ≤ j) (hu : j < 24535) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 24119 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows24535to24951 {j : Nat} (hl : 24535 ≤ j) (hu : j < 24951) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 24535 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows24119to24951 {j : Nat} (hl : 24119 ≤ j) (hu : j < 24951) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 24535 with h|h
  · exact rows24119to24535 hl h
  · exact rows24535to24951 h hu

set_option maxHeartbeats 8000000 in
theorem rows23288to24951 {j : Nat} (hl : 23288 ≤ j) (hu : j < 24951) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 24119 with h|h
  · exact rows23288to24119 hl h
  · exact rows24119to24951 h hu

set_option maxHeartbeats 8000000 in
theorem rows24951to25367 {j : Nat} (hl : 24951 ≤ j) (hu : j < 25367) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 24951 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows25367to25783 {j : Nat} (hl : 25367 ≤ j) (hu : j < 25783) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 25367 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows24951to25783 {j : Nat} (hl : 24951 ≤ j) (hu : j < 25783) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 25367 with h|h
  · exact rows24951to25367 hl h
  · exact rows25367to25783 h hu

set_option maxHeartbeats 8000000 in
theorem rows25783to26199 {j : Nat} (hl : 25783 ≤ j) (hu : j < 26199) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 25783 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows26199to26615 {j : Nat} (hl : 26199 ≤ j) (hu : j < 26615) : exam table targets j = true := by
  exact readSpan (show spanB (exam table targets) 26199 416 = true by decide +kernel) hl hu

set_option maxHeartbeats 8000000 in
theorem rows25783to26615 {j : Nat} (hl : 25783 ≤ j) (hu : j < 26615) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 26199 with h|h
  · exact rows25783to26199 hl h
  · exact rows26199to26615 h hu

set_option maxHeartbeats 8000000 in
theorem rows24951to26615 {j : Nat} (hl : 24951 ≤ j) (hu : j < 26615) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 25783 with h|h
  · exact rows24951to25783 hl h
  · exact rows25783to26615 h hu

set_option maxHeartbeats 8000000 in
theorem rows23288to26615 {j : Nat} (hl : 23288 ≤ j) (hu : j < 26615) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 24951 with h|h
  · exact rows23288to24951 hl h
  · exact rows24951to26615 h hu

set_option maxHeartbeats 8000000 in
theorem rows19961to26615 {j : Nat} (hl : 19961 ≤ j) (hu : j < 26615) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 23288 with h|h
  · exact rows19961to23288 hl h
  · exact rows23288to26615 h hu

set_option maxHeartbeats 8000000 in
theorem rows13307to26615 {j : Nat} (hl : 13307 ≤ j) (hu : j < 26615) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 19961 with h|h
  · exact rows13307to19961 hl h
  · exact rows19961to26615 h hu

set_option maxHeartbeats 8000000 in
theorem rows0to26615 {j : Nat} (hl : 0 ≤ j) (hu : j < 26615) : exam table targets j = true := by
  rcases Nat.lt_or_ge j 13307 with h|h
  · exact rows0to13307 hl h
  · exact rows13307to26615 h hu

theorem done : Classified 2 2 19 [(13307,13307)] :=
  certify table admissible (fun j hj => rows0to26615 (Nat.zero_le j) hj)

end G33.Case2x2
