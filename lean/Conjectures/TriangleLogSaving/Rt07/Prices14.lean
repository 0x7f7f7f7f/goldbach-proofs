import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p0 : slice 441 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p2 : slice 441 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p4 : slice 441 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p6 : slice 441 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p7 : slice 441 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p9 : slice 441 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p11 : slice 441 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p12 : slice 441 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p14 : slice 441 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p16 : slice 441 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q441p17 : slice 441 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q441 : exam 441 = true :=
  useSlice 441 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 441 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 441 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 441 13 [16,26,57,62] [235,236] [237,238]
    q441p0 q441p2) (mergeSlice 441 13 [16,26,57,62] [239,240] [241,242,243]
    q441p4 (mergeSlice 441 13 [16,26,57,62] [241] [242,243]
    q441p6 q441p7))) (mergeSlice 441 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 441 13 [16,26,57,62] [244,245] [246,247,248]
    q441p9 (mergeSlice 441 13 [16,26,57,62] [246] [247,248]
    q441p11 q441p12)) (mergeSlice 441 13 [16,26,57,62] [249,250] [251,252,253]
    q441p14 (mergeSlice 441 13 [16,26,57,62] [251] [252,253]
    q441p16 q441p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p0 : slice 442 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p2 : slice 442 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p4 : slice 442 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p6 : slice 442 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p7 : slice 442 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p9 : slice 442 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p11 : slice 442 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p12 : slice 442 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p14 : slice 442 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p16 : slice 442 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q442p17 : slice 442 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q442 : exam 442 = true :=
  useSlice 442 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 442 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 442 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 442 13 [16,26,57,62] [235,236] [237,238]
    q442p0 q442p2) (mergeSlice 442 13 [16,26,57,62] [239,240] [241,242,243]
    q442p4 (mergeSlice 442 13 [16,26,57,62] [241] [242,243]
    q442p6 q442p7))) (mergeSlice 442 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 442 13 [16,26,57,62] [244,245] [246,247,248]
    q442p9 (mergeSlice 442 13 [16,26,57,62] [246] [247,248]
    q442p11 q442p12)) (mergeSlice 442 13 [16,26,57,62] [249,250] [251,252,253]
    q442p14 (mergeSlice 442 13 [16,26,57,62] [251] [252,253]
    q442p16 q442p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p0 : slice 443 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p2 : slice 443 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p4 : slice 443 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p6 : slice 443 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p7 : slice 443 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p9 : slice 443 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p11 : slice 443 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p12 : slice 443 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p14 : slice 443 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p16 : slice 443 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q443p17 : slice 443 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q443 : exam 443 = true :=
  useSlice 443 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 443 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 443 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 443 13 [16,26,57,62] [235,236] [237,238]
    q443p0 q443p2) (mergeSlice 443 13 [16,26,57,62] [239,240] [241,242,243]
    q443p4 (mergeSlice 443 13 [16,26,57,62] [241] [242,243]
    q443p6 q443p7))) (mergeSlice 443 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 443 13 [16,26,57,62] [244,245] [246,247,248]
    q443p9 (mergeSlice 443 13 [16,26,57,62] [246] [247,248]
    q443p11 q443p12)) (mergeSlice 443 13 [16,26,57,62] [249,250] [251,252,253]
    q443p14 (mergeSlice 443 13 [16,26,57,62] [251] [252,253]
    q443p16 q443p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p0 : slice 444 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p2 : slice 444 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p4 : slice 444 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p6 : slice 444 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p7 : slice 444 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p9 : slice 444 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p11 : slice 444 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p12 : slice 444 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p14 : slice 444 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p16 : slice 444 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q444p17 : slice 444 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q444 : exam 444 = true :=
  useSlice 444 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 444 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 444 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 444 13 [16,26,57,62] [235,236] [237,238]
    q444p0 q444p2) (mergeSlice 444 13 [16,26,57,62] [239,240] [241,242,243]
    q444p4 (mergeSlice 444 13 [16,26,57,62] [241] [242,243]
    q444p6 q444p7))) (mergeSlice 444 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 444 13 [16,26,57,62] [244,245] [246,247,248]
    q444p9 (mergeSlice 444 13 [16,26,57,62] [246] [247,248]
    q444p11 q444p12)) (mergeSlice 444 13 [16,26,57,62] [249,250] [251,252,253]
    q444p14 (mergeSlice 444 13 [16,26,57,62] [251] [252,253]
    q444p16 q444p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p0 : slice 445 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p2 : slice 445 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p4 : slice 445 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p6 : slice 445 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p7 : slice 445 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p9 : slice 445 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p11 : slice 445 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p12 : slice 445 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p14 : slice 445 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p16 : slice 445 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q445p17 : slice 445 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q445 : exam 445 = true :=
  useSlice 445 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 445 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 445 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 445 13 [16,26,57,62] [235,236] [237,238]
    q445p0 q445p2) (mergeSlice 445 13 [16,26,57,62] [239,240] [241,242,243]
    q445p4 (mergeSlice 445 13 [16,26,57,62] [241] [242,243]
    q445p6 q445p7))) (mergeSlice 445 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 445 13 [16,26,57,62] [244,245] [246,247,248]
    q445p9 (mergeSlice 445 13 [16,26,57,62] [246] [247,248]
    q445p11 q445p12)) (mergeSlice 445 13 [16,26,57,62] [249,250] [251,252,253]
    q445p14 (mergeSlice 445 13 [16,26,57,62] [251] [252,253]
    q445p16 q445p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p0 : slice 446 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p2 : slice 446 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p4 : slice 446 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p6 : slice 446 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p7 : slice 446 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p9 : slice 446 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p11 : slice 446 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p12 : slice 446 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p14 : slice 446 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p16 : slice 446 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q446p17 : slice 446 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q446 : exam 446 = true :=
  useSlice 446 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 446 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 446 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 446 13 [16,26,57,62] [235,236] [237,238]
    q446p0 q446p2) (mergeSlice 446 13 [16,26,57,62] [239,240] [241,242,243]
    q446p4 (mergeSlice 446 13 [16,26,57,62] [241] [242,243]
    q446p6 q446p7))) (mergeSlice 446 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 446 13 [16,26,57,62] [244,245] [246,247,248]
    q446p9 (mergeSlice 446 13 [16,26,57,62] [246] [247,248]
    q446p11 q446p12)) (mergeSlice 446 13 [16,26,57,62] [249,250] [251,252,253]
    q446p14 (mergeSlice 446 13 [16,26,57,62] [251] [252,253]
    q446p16 q446p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q447 : exam 447 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q448 : exam 448 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q449 : exam 449 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q450 : exam 450 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q451 : exam 451 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices441 : Window Fits 441 452 :=
  (spanWindow Fits 441 446 452
  (spanWindow Fits 441 443 446
  (spanWindow Fits 441 442 443
  (single Fits 441 q441) (single Fits 442 q442)) (spanWindow Fits 443 444 446
  (single Fits 443 q443) (spanWindow Fits 444 445 446
  (single Fits 444 q444) (single Fits 445 q445)))) (spanWindow Fits 446 449 452
  (spanWindow Fits 446 447 449
  (single Fits 446 q446) (spanWindow Fits 447 448 449
  (single Fits 447 q447) (single Fits 448 q448))) (spanWindow Fits 449 450 452
  (single Fits 449 q449) (spanWindow Fits 450 451 452
  (single Fits 450 q450) (single Fits 451 q451)))))
end Crossing
end
