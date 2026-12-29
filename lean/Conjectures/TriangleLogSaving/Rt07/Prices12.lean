import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p0 : slice 429 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p2 : slice 429 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p4 : slice 429 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p6 : slice 429 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p7 : slice 429 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p9 : slice 429 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p11 : slice 429 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p12 : slice 429 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p14 : slice 429 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p16 : slice 429 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q429p17 : slice 429 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q429 : exam 429 = true :=
  useSlice 429 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 429 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 429 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 429 13 [16,26,57,62] [235,236] [237,238]
    q429p0 q429p2) (mergeSlice 429 13 [16,26,57,62] [239,240] [241,242,243]
    q429p4 (mergeSlice 429 13 [16,26,57,62] [241] [242,243]
    q429p6 q429p7))) (mergeSlice 429 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 429 13 [16,26,57,62] [244,245] [246,247,248]
    q429p9 (mergeSlice 429 13 [16,26,57,62] [246] [247,248]
    q429p11 q429p12)) (mergeSlice 429 13 [16,26,57,62] [249,250] [251,252,253]
    q429p14 (mergeSlice 429 13 [16,26,57,62] [251] [252,253]
    q429p16 q429p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p0 : slice 430 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p2 : slice 430 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p4 : slice 430 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p6 : slice 430 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p7 : slice 430 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p9 : slice 430 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p11 : slice 430 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p12 : slice 430 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p14 : slice 430 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p16 : slice 430 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q430p17 : slice 430 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q430 : exam 430 = true :=
  useSlice 430 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 430 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 430 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 430 13 [16,26,57,62] [235,236] [237,238]
    q430p0 q430p2) (mergeSlice 430 13 [16,26,57,62] [239,240] [241,242,243]
    q430p4 (mergeSlice 430 13 [16,26,57,62] [241] [242,243]
    q430p6 q430p7))) (mergeSlice 430 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 430 13 [16,26,57,62] [244,245] [246,247,248]
    q430p9 (mergeSlice 430 13 [16,26,57,62] [246] [247,248]
    q430p11 q430p12)) (mergeSlice 430 13 [16,26,57,62] [249,250] [251,252,253]
    q430p14 (mergeSlice 430 13 [16,26,57,62] [251] [252,253]
    q430p16 q430p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p0 : slice 431 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p2 : slice 431 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p4 : slice 431 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p6 : slice 431 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p7 : slice 431 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p9 : slice 431 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p11 : slice 431 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p12 : slice 431 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p14 : slice 431 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p16 : slice 431 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q431p17 : slice 431 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q431 : exam 431 = true :=
  useSlice 431 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 431 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 431 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 431 13 [16,26,57,62] [235,236] [237,238]
    q431p0 q431p2) (mergeSlice 431 13 [16,26,57,62] [239,240] [241,242,243]
    q431p4 (mergeSlice 431 13 [16,26,57,62] [241] [242,243]
    q431p6 q431p7))) (mergeSlice 431 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 431 13 [16,26,57,62] [244,245] [246,247,248]
    q431p9 (mergeSlice 431 13 [16,26,57,62] [246] [247,248]
    q431p11 q431p12)) (mergeSlice 431 13 [16,26,57,62] [249,250] [251,252,253]
    q431p14 (mergeSlice 431 13 [16,26,57,62] [251] [252,253]
    q431p16 q431p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p0 : slice 432 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p2 : slice 432 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p4 : slice 432 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p6 : slice 432 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p7 : slice 432 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p9 : slice 432 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p11 : slice 432 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p12 : slice 432 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p14 : slice 432 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p16 : slice 432 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q432p17 : slice 432 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q432 : exam 432 = true :=
  useSlice 432 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 432 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 432 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 432 13 [16,26,57,62] [235,236] [237,238]
    q432p0 q432p2) (mergeSlice 432 13 [16,26,57,62] [239,240] [241,242,243]
    q432p4 (mergeSlice 432 13 [16,26,57,62] [241] [242,243]
    q432p6 q432p7))) (mergeSlice 432 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 432 13 [16,26,57,62] [244,245] [246,247,248]
    q432p9 (mergeSlice 432 13 [16,26,57,62] [246] [247,248]
    q432p11 q432p12)) (mergeSlice 432 13 [16,26,57,62] [249,250] [251,252,253]
    q432p14 (mergeSlice 432 13 [16,26,57,62] [251] [252,253]
    q432p16 q432p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p0 : slice 433 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p2 : slice 433 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p4 : slice 433 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p6 : slice 433 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p7 : slice 433 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p9 : slice 433 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p11 : slice 433 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p12 : slice 433 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p14 : slice 433 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p16 : slice 433 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q433p17 : slice 433 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q433 : exam 433 = true :=
  useSlice 433 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 433 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 433 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 433 13 [16,26,57,62] [235,236] [237,238]
    q433p0 q433p2) (mergeSlice 433 13 [16,26,57,62] [239,240] [241,242,243]
    q433p4 (mergeSlice 433 13 [16,26,57,62] [241] [242,243]
    q433p6 q433p7))) (mergeSlice 433 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 433 13 [16,26,57,62] [244,245] [246,247,248]
    q433p9 (mergeSlice 433 13 [16,26,57,62] [246] [247,248]
    q433p11 q433p12)) (mergeSlice 433 13 [16,26,57,62] [249,250] [251,252,253]
    q433p14 (mergeSlice 433 13 [16,26,57,62] [251] [252,253]
    q433p16 q433p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p0 : slice 434 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p2 : slice 434 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p4 : slice 434 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p6 : slice 434 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p7 : slice 434 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p9 : slice 434 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p11 : slice 434 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p12 : slice 434 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p14 : slice 434 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p16 : slice 434 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q434p17 : slice 434 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q434 : exam 434 = true :=
  useSlice 434 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 434 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 434 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 434 13 [16,26,57,62] [235,236] [237,238]
    q434p0 q434p2) (mergeSlice 434 13 [16,26,57,62] [239,240] [241,242,243]
    q434p4 (mergeSlice 434 13 [16,26,57,62] [241] [242,243]
    q434p6 q434p7))) (mergeSlice 434 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 434 13 [16,26,57,62] [244,245] [246,247,248]
    q434p9 (mergeSlice 434 13 [16,26,57,62] [246] [247,248]
    q434p11 q434p12)) (mergeSlice 434 13 [16,26,57,62] [249,250] [251,252,253]
    q434p14 (mergeSlice 434 13 [16,26,57,62] [251] [252,253]
    q434p16 q434p17))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices429 : Window Fits 429 435 :=
  (spanWindow Fits 429 432 435
  (spanWindow Fits 429 430 432
  (single Fits 429 q429) (spanWindow Fits 430 431 432
  (single Fits 430 q430) (single Fits 431 q431))) (spanWindow Fits 432 433 435
  (single Fits 432 q432) (spanWindow Fits 433 434 435
  (single Fits 433 q433) (single Fits 434 q434))))
end Crossing
end
