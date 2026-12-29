import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q254p0 : slice 254 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q254p4 : slice 254 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q254p6 : slice 254 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q254p9 : slice 254 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q254p11 : slice 254 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q254p14 : slice 254 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q254p16 : slice 254 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q254 : exam 254 = true :=
  useSlice 254 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 254 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 254 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q254p0 (mergeSlice 254 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q254p4 q254p6)) (mergeSlice 254 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 254 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q254p9 q254p11) (mergeSlice 254 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q254p14 q254p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q255p0 : slice 255 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q255p4 : slice 255 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q255p6 : slice 255 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q255p9 : slice 255 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q255p11 : slice 255 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q255p14 : slice 255 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q255p16 : slice 255 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q255 : exam 255 = true :=
  useSlice 255 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 255 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 255 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q255p0 (mergeSlice 255 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q255p4 q255p6)) (mergeSlice 255 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 255 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q255p9 q255p11) (mergeSlice 255 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q255p14 q255p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q256p0 : slice 256 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q256p4 : slice 256 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q256p6 : slice 256 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q256p9 : slice 256 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q256p11 : slice 256 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q256p14 : slice 256 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q256p16 : slice 256 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q256 : exam 256 = true :=
  useSlice 256 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 256 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 256 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q256p0 (mergeSlice 256 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q256p4 q256p6)) (mergeSlice 256 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 256 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q256p9 q256p11) (mergeSlice 256 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q256p14 q256p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q257p0 : slice 257 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q257p4 : slice 257 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q257p6 : slice 257 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q257p9 : slice 257 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q257p11 : slice 257 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q257p14 : slice 257 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q257p16 : slice 257 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q257 : exam 257 = true :=
  useSlice 257 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 257 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 257 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q257p0 (mergeSlice 257 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q257p4 q257p6)) (mergeSlice 257 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 257 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q257p9 q257p11) (mergeSlice 257 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q257p14 q257p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q258p0 : slice 258 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q258p4 : slice 258 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q258p6 : slice 258 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q258p9 : slice 258 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q258p11 : slice 258 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q258p14 : slice 258 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q258p16 : slice 258 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q258 : exam 258 = true :=
  useSlice 258 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 258 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 258 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q258p0 (mergeSlice 258 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q258p4 q258p6)) (mergeSlice 258 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 258 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q258p9 q258p11) (mergeSlice 258 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q258p14 q258p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q259p0 : slice 259 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q259p4 : slice 259 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q259p6 : slice 259 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q259p9 : slice 259 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q259p11 : slice 259 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q259p14 : slice 259 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q259p16 : slice 259 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q259 : exam 259 = true :=
  useSlice 259 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 259 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 259 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q259p0 (mergeSlice 259 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q259p4 q259p6)) (mergeSlice 259 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 259 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q259p9 q259p11) (mergeSlice 259 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q259p14 q259p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q260p0 : slice 260 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q260p4 : slice 260 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q260p6 : slice 260 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q260p9 : slice 260 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q260p11 : slice 260 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q260p14 : slice 260 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q260p16 : slice 260 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q260 : exam 260 = true :=
  useSlice 260 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 260 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 260 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q260p0 (mergeSlice 260 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q260p4 q260p6)) (mergeSlice 260 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 260 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q260p9 q260p11) (mergeSlice 260 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q260p14 q260p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q261p0 : slice 261 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q261p4 : slice 261 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q261p6 : slice 261 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q261p9 : slice 261 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q261p11 : slice 261 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q261p14 : slice 261 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q261p16 : slice 261 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q261 : exam 261 = true :=
  useSlice 261 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 261 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 261 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q261p0 (mergeSlice 261 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q261p4 q261p6)) (mergeSlice 261 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 261 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q261p9 q261p11) (mergeSlice 261 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q261p14 q261p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q262p0 : slice 262 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q262p4 : slice 262 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q262p6 : slice 262 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q262p9 : slice 262 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q262p11 : slice 262 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q262p14 : slice 262 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q262p16 : slice 262 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q262 : exam 262 = true :=
  useSlice 262 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 262 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 262 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q262p0 (mergeSlice 262 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q262p4 q262p6)) (mergeSlice 262 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 262 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q262p9 q262p11) (mergeSlice 262 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q262p14 q262p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q263p0 : slice 263 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q263p4 : slice 263 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q263p6 : slice 263 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q263p9 : slice 263 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q263p11 : slice 263 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q263p14 : slice 263 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q263p16 : slice 263 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q263 : exam 263 = true :=
  useSlice 263 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 263 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 263 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q263p0 (mergeSlice 263 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q263p4 q263p6)) (mergeSlice 263 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 263 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q263p9 q263p11) (mergeSlice 263 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q263p14 q263p16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices254 : Window Fits 254 264 :=
  (spanWindow Fits 254 259 264
  (spanWindow Fits 254 256 259
  (spanWindow Fits 254 255 256
  (single Fits 254 q254) (single Fits 255 q255)) (spanWindow Fits 256 257 259
  (single Fits 256 q256) (spanWindow Fits 257 258 259
  (single Fits 257 q257) (single Fits 258 q258)))) (spanWindow Fits 259 261 264
  (spanWindow Fits 259 260 261
  (single Fits 259 q259) (single Fits 260 q260)) (spanWindow Fits 261 262 264
  (single Fits 261 q261) (spanWindow Fits 262 263 264
  (single Fits 262 q262) (single Fits 263 q263)))))
end Crossing
end
