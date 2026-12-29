import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q418p0 : slice 418 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q418p3 : slice 418 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q418p6 : slice 418 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q418p9 : slice 418 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q418 : exam 418 = true :=
  useSlice 418 5 [17,43,60] (by decide +kernel)
    (mergeSlice 418 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 418 5 [17,43,60] [95,96,97] [98,99,100]
    q418p0 q418p3) (mergeSlice 418 5 [17,43,60] [101,102,103] [104,105,106,107]
    q418p6 q418p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q419p0 : slice 419 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q419p3 : slice 419 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q419p6 : slice 419 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q419p9 : slice 419 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q419 : exam 419 = true :=
  useSlice 419 5 [17,43,60] (by decide +kernel)
    (mergeSlice 419 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 419 5 [17,43,60] [95,96,97] [98,99,100]
    q419p0 q419p3) (mergeSlice 419 5 [17,43,60] [101,102,103] [104,105,106,107]
    q419p6 q419p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q420p0 : slice 420 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q420p3 : slice 420 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q420p6 : slice 420 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q420p9 : slice 420 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q420 : exam 420 = true :=
  useSlice 420 5 [17,43,60] (by decide +kernel)
    (mergeSlice 420 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 420 5 [17,43,60] [95,96,97] [98,99,100]
    q420p0 q420p3) (mergeSlice 420 5 [17,43,60] [101,102,103] [104,105,106,107]
    q420p6 q420p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q421p0 : slice 421 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q421p3 : slice 421 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q421p6 : slice 421 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q421p9 : slice 421 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q421 : exam 421 = true :=
  useSlice 421 5 [17,43,60] (by decide +kernel)
    (mergeSlice 421 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 421 5 [17,43,60] [95,96,97] [98,99,100]
    q421p0 q421p3) (mergeSlice 421 5 [17,43,60] [101,102,103] [104,105,106,107]
    q421p6 q421p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q422p0 : slice 422 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q422p3 : slice 422 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q422p6 : slice 422 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q422p9 : slice 422 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q422 : exam 422 = true :=
  useSlice 422 5 [17,43,60] (by decide +kernel)
    (mergeSlice 422 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 422 5 [17,43,60] [95,96,97] [98,99,100]
    q422p0 q422p3) (mergeSlice 422 5 [17,43,60] [101,102,103] [104,105,106,107]
    q422p6 q422p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q423p0 : slice 423 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q423p3 : slice 423 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q423p6 : slice 423 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q423p9 : slice 423 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q423 : exam 423 = true :=
  useSlice 423 5 [17,43,60] (by decide +kernel)
    (mergeSlice 423 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 423 5 [17,43,60] [95,96,97] [98,99,100]
    q423p0 q423p3) (mergeSlice 423 5 [17,43,60] [101,102,103] [104,105,106,107]
    q423p6 q423p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q424p0 : slice 424 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q424p3 : slice 424 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q424p6 : slice 424 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q424p9 : slice 424 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q424 : exam 424 = true :=
  useSlice 424 5 [17,43,60] (by decide +kernel)
    (mergeSlice 424 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 424 5 [17,43,60] [95,96,97] [98,99,100]
    q424p0 q424p3) (mergeSlice 424 5 [17,43,60] [101,102,103] [104,105,106,107]
    q424p6 q424p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q425p0 : slice 425 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q425p3 : slice 425 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q425p6 : slice 425 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q425p9 : slice 425 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q425 : exam 425 = true :=
  useSlice 425 5 [17,43,60] (by decide +kernel)
    (mergeSlice 425 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 425 5 [17,43,60] [95,96,97] [98,99,100]
    q425p0 q425p3) (mergeSlice 425 5 [17,43,60] [101,102,103] [104,105,106,107]
    q425p6 q425p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p0 : slice 426 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p2 : slice 426 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p4 : slice 426 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p6 : slice 426 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p7 : slice 426 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p9 : slice 426 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p11 : slice 426 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p12 : slice 426 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p14 : slice 426 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p16 : slice 426 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q426p17 : slice 426 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q426 : exam 426 = true :=
  useSlice 426 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 426 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 426 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 426 13 [16,26,57,62] [235,236] [237,238]
    q426p0 q426p2) (mergeSlice 426 13 [16,26,57,62] [239,240] [241,242,243]
    q426p4 (mergeSlice 426 13 [16,26,57,62] [241] [242,243]
    q426p6 q426p7))) (mergeSlice 426 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 426 13 [16,26,57,62] [244,245] [246,247,248]
    q426p9 (mergeSlice 426 13 [16,26,57,62] [246] [247,248]
    q426p11 q426p12)) (mergeSlice 426 13 [16,26,57,62] [249,250] [251,252,253]
    q426p14 (mergeSlice 426 13 [16,26,57,62] [251] [252,253]
    q426p16 q426p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p0 : slice 427 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p2 : slice 427 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p4 : slice 427 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p6 : slice 427 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p7 : slice 427 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p9 : slice 427 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p11 : slice 427 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p12 : slice 427 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p14 : slice 427 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p16 : slice 427 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q427p17 : slice 427 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q427 : exam 427 = true :=
  useSlice 427 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 427 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 427 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 427 13 [16,26,57,62] [235,236] [237,238]
    q427p0 q427p2) (mergeSlice 427 13 [16,26,57,62] [239,240] [241,242,243]
    q427p4 (mergeSlice 427 13 [16,26,57,62] [241] [242,243]
    q427p6 q427p7))) (mergeSlice 427 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 427 13 [16,26,57,62] [244,245] [246,247,248]
    q427p9 (mergeSlice 427 13 [16,26,57,62] [246] [247,248]
    q427p11 q427p12)) (mergeSlice 427 13 [16,26,57,62] [249,250] [251,252,253]
    q427p14 (mergeSlice 427 13 [16,26,57,62] [251] [252,253]
    q427p16 q427p17))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p0 : slice 428 [13,16,26,57,62] [235,236] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p2 : slice 428 [13,16,26,57,62] [237,238] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p4 : slice 428 [13,16,26,57,62] [239,240] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p6 : slice 428 [13,16,26,57,62] [241] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p7 : slice 428 [13,16,26,57,62] [242,243] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p9 : slice 428 [13,16,26,57,62] [244,245] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p11 : slice 428 [13,16,26,57,62] [246] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p12 : slice 428 [13,16,26,57,62] [247,248] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p14 : slice 428 [13,16,26,57,62] [249,250] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p16 : slice 428 [13,16,26,57,62] [251] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q428p17 : slice 428 [13,16,26,57,62] [252,253] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q428 : exam 428 = true :=
  useSlice 428 13 [16,26,57,62] (by decide +kernel)
    (mergeSlice 428 13 [16,26,57,62] [235,236,237,238,239,240,241,242,243] [244,245,246,247,248,249,250,251,252,253]
    (mergeSlice 428 13 [16,26,57,62] [235,236,237,238] [239,240,241,242,243]
    (mergeSlice 428 13 [16,26,57,62] [235,236] [237,238]
    q428p0 q428p2) (mergeSlice 428 13 [16,26,57,62] [239,240] [241,242,243]
    q428p4 (mergeSlice 428 13 [16,26,57,62] [241] [242,243]
    q428p6 q428p7))) (mergeSlice 428 13 [16,26,57,62] [244,245,246,247,248] [249,250,251,252,253]
    (mergeSlice 428 13 [16,26,57,62] [244,245] [246,247,248]
    q428p9 (mergeSlice 428 13 [16,26,57,62] [246] [247,248]
    q428p11 q428p12)) (mergeSlice 428 13 [16,26,57,62] [249,250] [251,252,253]
    q428p14 (mergeSlice 428 13 [16,26,57,62] [251] [252,253]
    q428p16 q428p17))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices418 : Window Fits 418 429 :=
  (spanWindow Fits 418 423 429
  (spanWindow Fits 418 420 423
  (spanWindow Fits 418 419 420
  (single Fits 418 q418) (single Fits 419 q419)) (spanWindow Fits 420 421 423
  (single Fits 420 q420) (spanWindow Fits 421 422 423
  (single Fits 421 q421) (single Fits 422 q422)))) (spanWindow Fits 423 426 429
  (spanWindow Fits 423 424 426
  (single Fits 423 q423) (spanWindow Fits 424 425 426
  (single Fits 424 q424) (single Fits 425 q425))) (spanWindow Fits 426 427 429
  (single Fits 426 q426) (spanWindow Fits 427 428 429
  (single Fits 427 q427) (single Fits 428 q428)))))
end Crossing
end
