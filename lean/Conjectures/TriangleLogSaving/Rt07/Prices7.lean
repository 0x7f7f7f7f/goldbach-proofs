import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q264p0 : slice 264 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q264p4 : slice 264 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q264p6 : slice 264 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q264p9 : slice 264 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q264p11 : slice 264 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q264p14 : slice 264 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q264p16 : slice 264 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q264 : exam 264 = true :=
  useSlice 264 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 264 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 264 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q264p0 (mergeSlice 264 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q264p4 q264p6)) (mergeSlice 264 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 264 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q264p9 q264p11) (mergeSlice 264 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q264p14 q264p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q265p0 : slice 265 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q265p4 : slice 265 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q265p6 : slice 265 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q265p9 : slice 265 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q265p11 : slice 265 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q265p14 : slice 265 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q265p16 : slice 265 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q265 : exam 265 = true :=
  useSlice 265 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 265 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 265 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q265p0 (mergeSlice 265 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q265p4 q265p6)) (mergeSlice 265 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 265 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q265p9 q265p11) (mergeSlice 265 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q265p14 q265p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q266p0 : slice 266 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q266p4 : slice 266 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q266p6 : slice 266 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q266p9 : slice 266 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q266p11 : slice 266 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q266p14 : slice 266 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q266p16 : slice 266 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q266 : exam 266 = true :=
  useSlice 266 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 266 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 266 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q266p0 (mergeSlice 266 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q266p4 q266p6)) (mergeSlice 266 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 266 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q266p9 q266p11) (mergeSlice 266 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q266p14 q266p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q267p0 : slice 267 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q267p4 : slice 267 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q267p6 : slice 267 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q267p9 : slice 267 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q267p11 : slice 267 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q267p14 : slice 267 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q267p16 : slice 267 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q267 : exam 267 = true :=
  useSlice 267 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 267 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 267 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q267p0 (mergeSlice 267 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q267p4 q267p6)) (mergeSlice 267 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 267 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q267p9 q267p11) (mergeSlice 267 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q267p14 q267p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q268p0 : slice 268 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q268p4 : slice 268 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q268p6 : slice 268 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q268p9 : slice 268 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q268p11 : slice 268 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q268p14 : slice 268 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q268p16 : slice 268 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q268 : exam 268 = true :=
  useSlice 268 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 268 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 268 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q268p0 (mergeSlice 268 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q268p4 q268p6)) (mergeSlice 268 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 268 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q268p9 q268p11) (mergeSlice 268 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q268p14 q268p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q269p0 : slice 269 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q269p4 : slice 269 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q269p6 : slice 269 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q269p9 : slice 269 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q269p11 : slice 269 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q269p14 : slice 269 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q269p16 : slice 269 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q269 : exam 269 = true :=
  useSlice 269 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 269 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 269 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q269p0 (mergeSlice 269 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q269p4 q269p6)) (mergeSlice 269 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 269 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q269p9 q269p11) (mergeSlice 269 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q269p14 q269p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q270p0 : slice 270 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q270p4 : slice 270 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q270p6 : slice 270 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q270p9 : slice 270 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q270p11 : slice 270 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q270p14 : slice 270 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q270p16 : slice 270 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q270 : exam 270 = true :=
  useSlice 270 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 270 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 270 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q270p0 (mergeSlice 270 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q270p4 q270p6)) (mergeSlice 270 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 270 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q270p9 q270p11) (mergeSlice 270 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q270p14 q270p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q271p0 : slice 271 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q271p4 : slice 271 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q271p6 : slice 271 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q271p9 : slice 271 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q271p11 : slice 271 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q271p14 : slice 271 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q271p16 : slice 271 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q271 : exam 271 = true :=
  useSlice 271 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 271 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 271 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q271p0 (mergeSlice 271 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q271p4 q271p6)) (mergeSlice 271 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 271 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q271p9 q271p11) (mergeSlice 271 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q271p14 q271p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q272p0 : slice 272 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q272p4 : slice 272 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q272p6 : slice 272 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q272p9 : slice 272 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q272p11 : slice 272 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q272p14 : slice 272 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q272p16 : slice 272 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q272 : exam 272 = true :=
  useSlice 272 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 272 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 272 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q272p0 (mergeSlice 272 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q272p4 q272p6)) (mergeSlice 272 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 272 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q272p9 q272p11) (mergeSlice 272 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q272p14 q272p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q273p0 : slice 273 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q273p4 : slice 273 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q273p6 : slice 273 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q273p9 : slice 273 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q273p11 : slice 273 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q273p14 : slice 273 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q273p16 : slice 273 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q273 : exam 273 = true :=
  useSlice 273 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 273 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 273 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q273p0 (mergeSlice 273 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q273p4 q273p6)) (mergeSlice 273 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 273 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q273p9 q273p11) (mergeSlice 273 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q273p14 q273p16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices264 : Window Fits 264 274 :=
  (spanWindow Fits 264 269 274
  (spanWindow Fits 264 266 269
  (spanWindow Fits 264 265 266
  (single Fits 264 q264) (single Fits 265 q265)) (spanWindow Fits 266 267 269
  (single Fits 266 q266) (spanWindow Fits 267 268 269
  (single Fits 267 q267) (single Fits 268 q268)))) (spanWindow Fits 269 271 274
  (spanWindow Fits 269 270 271
  (single Fits 269 q269) (single Fits 270 q270)) (spanWindow Fits 271 272 274
  (single Fits 271 q271) (spanWindow Fits 272 273 274
  (single Fits 272 q272) (single Fits 273 q273)))))
end Crossing
end
