import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q284p0 : slice 284 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q284p4 : slice 284 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q284p6 : slice 284 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q284p9 : slice 284 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q284p11 : slice 284 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q284p14 : slice 284 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q284p16 : slice 284 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q284 : exam 284 = true :=
  useSlice 284 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 284 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 284 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q284p0 (mergeSlice 284 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q284p4 q284p6)) (mergeSlice 284 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 284 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q284p9 q284p11) (mergeSlice 284 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q284p14 q284p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q285p0 : slice 285 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q285p3 : slice 285 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q285p6 : slice 285 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q285p9 : slice 285 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q285 : exam 285 = true :=
  useSlice 285 9 [33,46,59] (by decide +kernel)
    (mergeSlice 285 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 285 9 [33,46,59] [165,166,167] [168,169,170]
    q285p0 q285p3) (mergeSlice 285 9 [33,46,59] [171,172,173] [174,175,176,177]
    q285p6 q285p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q286p0 : slice 286 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q286p3 : slice 286 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q286p6 : slice 286 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q286p9 : slice 286 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q286 : exam 286 = true :=
  useSlice 286 9 [33,46,59] (by decide +kernel)
    (mergeSlice 286 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 286 9 [33,46,59] [165,166,167] [168,169,170]
    q286p0 q286p3) (mergeSlice 286 9 [33,46,59] [171,172,173] [174,175,176,177]
    q286p6 q286p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q287p0 : slice 287 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q287p3 : slice 287 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q287p6 : slice 287 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q287p9 : slice 287 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q287 : exam 287 = true :=
  useSlice 287 9 [33,46,59] (by decide +kernel)
    (mergeSlice 287 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 287 9 [33,46,59] [165,166,167] [168,169,170]
    q287p0 q287p3) (mergeSlice 287 9 [33,46,59] [171,172,173] [174,175,176,177]
    q287p6 q287p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q288p0 : slice 288 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q288p3 : slice 288 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q288p6 : slice 288 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q288p9 : slice 288 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q288 : exam 288 = true :=
  useSlice 288 9 [33,46,59] (by decide +kernel)
    (mergeSlice 288 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 288 9 [33,46,59] [165,166,167] [168,169,170]
    q288p0 q288p3) (mergeSlice 288 9 [33,46,59] [171,172,173] [174,175,176,177]
    q288p6 q288p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q289p0 : slice 289 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q289p3 : slice 289 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q289p6 : slice 289 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q289p9 : slice 289 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q289 : exam 289 = true :=
  useSlice 289 9 [33,46,59] (by decide +kernel)
    (mergeSlice 289 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 289 9 [33,46,59] [165,166,167] [168,169,170]
    q289p0 q289p3) (mergeSlice 289 9 [33,46,59] [171,172,173] [174,175,176,177]
    q289p6 q289p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q290p0 : slice 290 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q290p3 : slice 290 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q290p6 : slice 290 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q290p9 : slice 290 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q290 : exam 290 = true :=
  useSlice 290 9 [33,46,59] (by decide +kernel)
    (mergeSlice 290 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 290 9 [33,46,59] [165,166,167] [168,169,170]
    q290p0 q290p3) (mergeSlice 290 9 [33,46,59] [171,172,173] [174,175,176,177]
    q290p6 q290p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q291p0 : slice 291 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q291p3 : slice 291 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q291p6 : slice 291 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q291p9 : slice 291 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q291 : exam 291 = true :=
  useSlice 291 9 [33,46,59] (by decide +kernel)
    (mergeSlice 291 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 291 9 [33,46,59] [165,166,167] [168,169,170]
    q291p0 q291p3) (mergeSlice 291 9 [33,46,59] [171,172,173] [174,175,176,177]
    q291p6 q291p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q292p0 : slice 292 [9,33,46,59] [165,166,167] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q292p3 : slice 292 [9,33,46,59] [168,169,170] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q292p6 : slice 292 [9,33,46,59] [171,172,173] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q292p9 : slice 292 [9,33,46,59] [174,175,176,177] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q292 : exam 292 = true :=
  useSlice 292 9 [33,46,59] (by decide +kernel)
    (mergeSlice 292 9 [33,46,59] [165,166,167,168,169,170] [171,172,173,174,175,176,177]
    (mergeSlice 292 9 [33,46,59] [165,166,167] [168,169,170]
    q292p0 q292p3) (mergeSlice 292 9 [33,46,59] [171,172,173] [174,175,176,177]
    q292p6 q292p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q293 : exam 293 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q294 : exam 294 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q295 : exam 295 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q296 : exam 296 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q297 : exam 297 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q298 : exam 298 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q299 : exam 299 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q300 : exam 300 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q301 : exam 301 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q302 : exam 302 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q303 : exam 303 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q304 : exam 304 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q305 : exam 305 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q306 : exam 306 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q307 : exam 307 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q308 : exam 308 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q309 : exam 309 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q310 : exam 310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q311 : exam 311 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q312 : exam 312 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q313 : exam 313 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q314 : exam 314 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q315 : exam 315 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q316 : exam 316 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q317 : exam 317 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q318 : exam 318 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q319 : exam 319 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q320 : exam 320 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q321p0 : slice 321 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q321p4 : slice 321 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q321p9 : slice 321 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q321p14 : slice 321 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q321 : exam 321 = true :=
  useSlice 321 1 [32,39,63] (by decide +kernel)
    (mergeSlice 321 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 321 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q321p0 q321p4) (mergeSlice 321 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q321p9 q321p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q322p0 : slice 322 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q322p4 : slice 322 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q322p9 : slice 322 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q322p14 : slice 322 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q322 : exam 322 = true :=
  useSlice 322 1 [32,39,63] (by decide +kernel)
    (mergeSlice 322 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 322 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q322p0 q322p4) (mergeSlice 322 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q322p9 q322p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q323p0 : slice 323 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q323p4 : slice 323 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q323p9 : slice 323 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q323p14 : slice 323 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q323 : exam 323 = true :=
  useSlice 323 1 [32,39,63] (by decide +kernel)
    (mergeSlice 323 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 323 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q323p0 q323p4) (mergeSlice 323 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q323p9 q323p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q324p0 : slice 324 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q324p4 : slice 324 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q324p9 : slice 324 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q324p14 : slice 324 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q324 : exam 324 = true :=
  useSlice 324 1 [32,39,63] (by decide +kernel)
    (mergeSlice 324 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 324 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q324p0 q324p4) (mergeSlice 324 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q324p9 q324p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q325p0 : slice 325 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q325p4 : slice 325 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q325p9 : slice 325 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q325p14 : slice 325 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q325 : exam 325 = true :=
  useSlice 325 1 [32,39,63] (by decide +kernel)
    (mergeSlice 325 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 325 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q325p0 q325p4) (mergeSlice 325 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q325p9 q325p14))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices284 : Window Fits 284 326 :=
  (spanWindow Fits 284 305 326
  (spanWindow Fits 284 294 305
  (spanWindow Fits 284 289 294
  (spanWindow Fits 284 286 289
  (spanWindow Fits 284 285 286
  (single Fits 284 q284) (single Fits 285 q285)) (spanWindow Fits 286 287 289
  (single Fits 286 q286) (spanWindow Fits 287 288 289
  (single Fits 287 q287) (single Fits 288 q288)))) (spanWindow Fits 289 291 294
  (spanWindow Fits 289 290 291
  (single Fits 289 q289) (single Fits 290 q290)) (spanWindow Fits 291 292 294
  (single Fits 291 q291) (spanWindow Fits 292 293 294
  (single Fits 292 q292) (single Fits 293 q293))))) (spanWindow Fits 294 299 305
  (spanWindow Fits 294 296 299
  (spanWindow Fits 294 295 296
  (single Fits 294 q294) (single Fits 295 q295)) (spanWindow Fits 296 297 299
  (single Fits 296 q296) (spanWindow Fits 297 298 299
  (single Fits 297 q297) (single Fits 298 q298)))) (spanWindow Fits 299 302 305
  (spanWindow Fits 299 300 302
  (single Fits 299 q299) (spanWindow Fits 300 301 302
  (single Fits 300 q300) (single Fits 301 q301))) (spanWindow Fits 302 303 305
  (single Fits 302 q302) (spanWindow Fits 303 304 305
  (single Fits 303 q303) (single Fits 304 q304)))))) (spanWindow Fits 305 315 326
  (spanWindow Fits 305 310 315
  (spanWindow Fits 305 307 310
  (spanWindow Fits 305 306 307
  (single Fits 305 q305) (single Fits 306 q306)) (spanWindow Fits 307 308 310
  (single Fits 307 q307) (spanWindow Fits 308 309 310
  (single Fits 308 q308) (single Fits 309 q309)))) (spanWindow Fits 310 312 315
  (spanWindow Fits 310 311 312
  (single Fits 310 q310) (single Fits 311 q311)) (spanWindow Fits 312 313 315
  (single Fits 312 q312) (spanWindow Fits 313 314 315
  (single Fits 313 q313) (single Fits 314 q314))))) (spanWindow Fits 315 320 326
  (spanWindow Fits 315 317 320
  (spanWindow Fits 315 316 317
  (single Fits 315 q315) (single Fits 316 q316)) (spanWindow Fits 317 318 320
  (single Fits 317 q317) (spanWindow Fits 318 319 320
  (single Fits 318 q318) (single Fits 319 q319)))) (spanWindow Fits 320 323 326
  (spanWindow Fits 320 321 323
  (single Fits 320 q320) (spanWindow Fits 321 322 323
  (single Fits 321 q321) (single Fits 322 q322))) (spanWindow Fits 323 324 326
  (single Fits 323 q323) (spanWindow Fits 324 325 326
  (single Fits 324 q324) (single Fits 325 q325)))))))
end Crossing
end
