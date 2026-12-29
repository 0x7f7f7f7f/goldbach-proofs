import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q274p0 : slice 274 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q274p4 : slice 274 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q274p6 : slice 274 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q274p9 : slice 274 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q274p11 : slice 274 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q274p14 : slice 274 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q274p16 : slice 274 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q274 : exam 274 = true :=
  useSlice 274 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 274 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 274 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q274p0 (mergeSlice 274 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q274p4 q274p6)) (mergeSlice 274 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 274 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q274p9 q274p11) (mergeSlice 274 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q274p14 q274p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q275p0 : slice 275 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q275p4 : slice 275 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q275p6 : slice 275 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q275p9 : slice 275 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q275p11 : slice 275 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q275p14 : slice 275 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q275p16 : slice 275 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q275 : exam 275 = true :=
  useSlice 275 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 275 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 275 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q275p0 (mergeSlice 275 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q275p4 q275p6)) (mergeSlice 275 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 275 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q275p9 q275p11) (mergeSlice 275 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q275p14 q275p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q276p0 : slice 276 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q276p4 : slice 276 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q276p6 : slice 276 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q276p9 : slice 276 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q276p11 : slice 276 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q276p14 : slice 276 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q276p16 : slice 276 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q276 : exam 276 = true :=
  useSlice 276 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 276 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 276 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q276p0 (mergeSlice 276 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q276p4 q276p6)) (mergeSlice 276 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 276 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q276p9 q276p11) (mergeSlice 276 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q276p14 q276p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q277p0 : slice 277 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q277p4 : slice 277 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q277p6 : slice 277 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q277p9 : slice 277 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q277p11 : slice 277 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q277p14 : slice 277 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q277p16 : slice 277 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q277 : exam 277 = true :=
  useSlice 277 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 277 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 277 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q277p0 (mergeSlice 277 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q277p4 q277p6)) (mergeSlice 277 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 277 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q277p9 q277p11) (mergeSlice 277 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q277p14 q277p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q278p0 : slice 278 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q278p4 : slice 278 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q278p6 : slice 278 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q278p9 : slice 278 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q278p11 : slice 278 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q278p14 : slice 278 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q278p16 : slice 278 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q278 : exam 278 = true :=
  useSlice 278 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 278 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 278 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q278p0 (mergeSlice 278 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q278p4 q278p6)) (mergeSlice 278 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 278 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q278p9 q278p11) (mergeSlice 278 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q278p14 q278p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q279p0 : slice 279 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q279p4 : slice 279 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q279p6 : slice 279 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q279p9 : slice 279 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q279p11 : slice 279 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q279p14 : slice 279 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q279p16 : slice 279 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q279 : exam 279 = true :=
  useSlice 279 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 279 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 279 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q279p0 (mergeSlice 279 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q279p4 q279p6)) (mergeSlice 279 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 279 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q279p9 q279p11) (mergeSlice 279 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q279p14 q279p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q280p0 : slice 280 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q280p4 : slice 280 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q280p6 : slice 280 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q280p9 : slice 280 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q280p11 : slice 280 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q280p14 : slice 280 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q280p16 : slice 280 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q280 : exam 280 = true :=
  useSlice 280 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 280 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 280 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q280p0 (mergeSlice 280 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q280p4 q280p6)) (mergeSlice 280 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 280 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q280p9 q280p11) (mergeSlice 280 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q280p14 q280p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q281p0 : slice 281 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q281p4 : slice 281 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q281p6 : slice 281 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q281p9 : slice 281 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q281p11 : slice 281 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q281p14 : slice 281 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q281p16 : slice 281 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q281 : exam 281 = true :=
  useSlice 281 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 281 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 281 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q281p0 (mergeSlice 281 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q281p4 q281p6)) (mergeSlice 281 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 281 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q281p9 q281p11) (mergeSlice 281 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q281p14 q281p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q282p0 : slice 282 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q282p4 : slice 282 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q282p6 : slice 282 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q282p9 : slice 282 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q282p11 : slice 282 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q282p14 : slice 282 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q282p16 : slice 282 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q282 : exam 282 = true :=
  useSlice 282 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 282 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 282 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q282p0 (mergeSlice 282 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q282p4 q282p6)) (mergeSlice 282 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 282 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q282p9 q282p11) (mergeSlice 282 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q282p14 q282p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q283p0 : slice 283 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q283p4 : slice 283 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q283p6 : slice 283 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q283p9 : slice 283 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q283p11 : slice 283 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q283p14 : slice 283 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q283p16 : slice 283 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q283 : exam 283 = true :=
  useSlice 283 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 283 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 283 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q283p0 (mergeSlice 283 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q283p4 q283p6)) (mergeSlice 283 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 283 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q283p9 q283p11) (mergeSlice 283 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q283p14 q283p16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices274 : Window Fits 274 284 :=
  (spanWindow Fits 274 279 284
  (spanWindow Fits 274 276 279
  (spanWindow Fits 274 275 276
  (single Fits 274 q274) (single Fits 275 q275)) (spanWindow Fits 276 277 279
  (single Fits 276 q276) (spanWindow Fits 277 278 279
  (single Fits 277 q277) (single Fits 278 q278)))) (spanWindow Fits 279 281 284
  (spanWindow Fits 279 280 281
  (single Fits 279 q279) (single Fits 280 q280)) (spanWindow Fits 281 282 284
  (single Fits 281 q281) (spanWindow Fits 282 283 284
  (single Fits 282 q282) (single Fits 283 q283)))))
end Crossing
end
