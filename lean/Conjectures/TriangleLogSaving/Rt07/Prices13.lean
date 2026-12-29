import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p0 : slice 435 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p2 : slice 435 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p4 : slice 435 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p6 : slice 435 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p7 : slice 435 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p9 : slice 435 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p11 : slice 435 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p12 : slice 435 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p14 : slice 435 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p16 : slice 435 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q435p17 : slice 435 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q435 : exam 435 = true :=
  useSlice 435 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 435 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 435 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 435 13 [16,26,57,62] [235,236] [237,238]
    q435p0 q435p2) (mergeSlice 435 13 [16,26,57,62] [239,240] [241,242,243]
    q435p4 (mergeSlice 435 13 [16,26,57,62] [241] [242,243]
    q435p6 q435p7))) (mergeSlice 435 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 435 13 [16,26,57,62] [244,245] [246,247,248]
    q435p9 (mergeSlice 435 13 [16,26,57,62] [246] [247,248]
    q435p11 q435p12)) (mergeSlice 435 13 [16,26,57,62] [249,250] [251,252,253]
    q435p14 (mergeSlice 435 13 [16,26,57,62] [251] [252,253]
    q435p16 q435p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p0 : slice 436 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p2 : slice 436 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p4 : slice 436 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p6 : slice 436 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p7 : slice 436 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p9 : slice 436 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p11 : slice 436 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p12 : slice 436 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p14 : slice 436 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p16 : slice 436 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q436p17 : slice 436 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q436 : exam 436 = true :=
  useSlice 436 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 436 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 436 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 436 13 [16,26,57,62] [235,236] [237,238]
    q436p0 q436p2) (mergeSlice 436 13 [16,26,57,62] [239,240] [241,242,243]
    q436p4 (mergeSlice 436 13 [16,26,57,62] [241] [242,243]
    q436p6 q436p7))) (mergeSlice 436 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 436 13 [16,26,57,62] [244,245] [246,247,248]
    q436p9 (mergeSlice 436 13 [16,26,57,62] [246] [247,248]
    q436p11 q436p12)) (mergeSlice 436 13 [16,26,57,62] [249,250] [251,252,253]
    q436p14 (mergeSlice 436 13 [16,26,57,62] [251] [252,253]
    q436p16 q436p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p0 : slice 437 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p2 : slice 437 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p4 : slice 437 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p6 : slice 437 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p7 : slice 437 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p9 : slice 437 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p11 : slice 437 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p12 : slice 437 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p14 : slice 437 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p16 : slice 437 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q437p17 : slice 437 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q437 : exam 437 = true :=
  useSlice 437 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 437 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 437 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 437 13 [16,26,57,62] [235,236] [237,238]
    q437p0 q437p2) (mergeSlice 437 13 [16,26,57,62] [239,240] [241,242,243]
    q437p4 (mergeSlice 437 13 [16,26,57,62] [241] [242,243]
    q437p6 q437p7))) (mergeSlice 437 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 437 13 [16,26,57,62] [244,245] [246,247,248]
    q437p9 (mergeSlice 437 13 [16,26,57,62] [246] [247,248]
    q437p11 q437p12)) (mergeSlice 437 13 [16,26,57,62] [249,250] [251,252,253]
    q437p14 (mergeSlice 437 13 [16,26,57,62] [251] [252,253]
    q437p16 q437p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p0 : slice 438 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p2 : slice 438 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p4 : slice 438 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p6 : slice 438 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p7 : slice 438 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p9 : slice 438 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p11 : slice 438 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p12 : slice 438 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p14 : slice 438 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p16 : slice 438 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q438p17 : slice 438 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q438 : exam 438 = true :=
  useSlice 438 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 438 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 438 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 438 13 [16,26,57,62] [235,236] [237,238]
    q438p0 q438p2) (mergeSlice 438 13 [16,26,57,62] [239,240] [241,242,243]
    q438p4 (mergeSlice 438 13 [16,26,57,62] [241] [242,243]
    q438p6 q438p7))) (mergeSlice 438 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 438 13 [16,26,57,62] [244,245] [246,247,248]
    q438p9 (mergeSlice 438 13 [16,26,57,62] [246] [247,248]
    q438p11 q438p12)) (mergeSlice 438 13 [16,26,57,62] [249,250] [251,252,253]
    q438p14 (mergeSlice 438 13 [16,26,57,62] [251] [252,253]
    q438p16 q438p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p0 : slice 439 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p2 : slice 439 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p4 : slice 439 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p6 : slice 439 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p7 : slice 439 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p9 : slice 439 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p11 : slice 439 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p12 : slice 439 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p14 : slice 439 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p16 : slice 439 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q439p17 : slice 439 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q439 : exam 439 = true :=
  useSlice 439 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 439 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 439 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 439 13 [16,26,57,62] [235,236] [237,238]
    q439p0 q439p2) (mergeSlice 439 13 [16,26,57,62] [239,240] [241,242,243]
    q439p4 (mergeSlice 439 13 [16,26,57,62] [241] [242,243]
    q439p6 q439p7))) (mergeSlice 439 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 439 13 [16,26,57,62] [244,245] [246,247,248]
    q439p9 (mergeSlice 439 13 [16,26,57,62] [246] [247,248]
    q439p11 q439p12)) (mergeSlice 439 13 [16,26,57,62] [249,250] [251,252,253]
    q439p14 (mergeSlice 439 13 [16,26,57,62] [251] [252,253]
    q439p16 q439p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p0 : slice 440 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p2 : slice 440 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p4 : slice 440 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p6 : slice 440 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p7 : slice 440 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p9 : slice 440 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p11 : slice 440 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p12 : slice 440 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p14 : slice 440 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p16 : slice 440 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q440p17 : slice 440 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q440 : exam 440 = true :=
  useSlice 440 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 440 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 440 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 440 13 [16,26,57,62] [235,236] [237,238]
    q440p0 q440p2) (mergeSlice 440 13 [16,26,57,62] [239,240] [241,242,243]
    q440p4 (mergeSlice 440 13 [16,26,57,62] [241] [242,243]
    q440p6 q440p7))) (mergeSlice 440 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 440 13 [16,26,57,62] [244,245] [246,247,248]
    q440p9 (mergeSlice 440 13 [16,26,57,62] [246] [247,248]
    q440p11 q440p12)) (mergeSlice 440 13 [16,26,57,62] [249,250] [251,252,253]
    q440p14 (mergeSlice 440 13 [16,26,57,62] [251] [252,253]
    q440p16 q440p17))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices435 : Window Fits 435 441 :=
  (spanWindow Fits 435 438 441
  (spanWindow Fits 435 436 438
  (single Fits 435 q435) (spanWindow Fits 436 437 438
  (single Fits 436 q436) (single Fits 437 q437))) (spanWindow Fits 438 439 441
  (single Fits 438 q438) (spanWindow Fits 439 440 441
  (single Fits 439 q439) (single Fits 440 q440))))
end Crossing
end
