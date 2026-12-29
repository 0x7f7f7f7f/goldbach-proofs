import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q224p0 : slice 224 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q224p4 : slice 224 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q224p6 : slice 224 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q224p9 : slice 224 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q224p11 : slice 224 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q224p14 : slice 224 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q224p16 : slice 224 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q224 : exam 224 = true :=
  useSlice 224 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 224 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 224 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q224p0 (mergeSlice 224 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q224p4 q224p6)) (mergeSlice 224 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 224 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q224p9 q224p11) (mergeSlice 224 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q224p14 q224p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q225p0 : slice 225 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q225p4 : slice 225 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q225p6 : slice 225 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q225p9 : slice 225 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q225p11 : slice 225 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q225p14 : slice 225 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q225p16 : slice 225 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q225 : exam 225 = true :=
  useSlice 225 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 225 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 225 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q225p0 (mergeSlice 225 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q225p4 q225p6)) (mergeSlice 225 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 225 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q225p9 q225p11) (mergeSlice 225 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q225p14 q225p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q226p0 : slice 226 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q226p4 : slice 226 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q226p6 : slice 226 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q226p9 : slice 226 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q226p11 : slice 226 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q226p14 : slice 226 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q226p16 : slice 226 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q226 : exam 226 = true :=
  useSlice 226 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 226 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 226 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q226p0 (mergeSlice 226 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q226p4 q226p6)) (mergeSlice 226 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 226 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q226p9 q226p11) (mergeSlice 226 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q226p14 q226p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q227p0 : slice 227 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q227p4 : slice 227 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q227p6 : slice 227 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q227p9 : slice 227 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q227p11 : slice 227 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q227p14 : slice 227 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q227p16 : slice 227 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q227 : exam 227 = true :=
  useSlice 227 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 227 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 227 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q227p0 (mergeSlice 227 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q227p4 q227p6)) (mergeSlice 227 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 227 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q227p9 q227p11) (mergeSlice 227 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q227p14 q227p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q228p0 : slice 228 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q228p4 : slice 228 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q228p6 : slice 228 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q228p9 : slice 228 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q228p11 : slice 228 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q228p14 : slice 228 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q228p16 : slice 228 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q228 : exam 228 = true :=
  useSlice 228 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 228 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 228 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q228p0 (mergeSlice 228 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q228p4 q228p6)) (mergeSlice 228 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 228 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q228p9 q228p11) (mergeSlice 228 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q228p14 q228p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q229p0 : slice 229 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q229p4 : slice 229 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q229p6 : slice 229 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q229p9 : slice 229 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q229p11 : slice 229 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q229p14 : slice 229 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q229p16 : slice 229 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q229 : exam 229 = true :=
  useSlice 229 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 229 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 229 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q229p0 (mergeSlice 229 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q229p4 q229p6)) (mergeSlice 229 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 229 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q229p9 q229p11) (mergeSlice 229 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q229p14 q229p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q230p0 : slice 230 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q230p4 : slice 230 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q230p6 : slice 230 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q230p9 : slice 230 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q230p11 : slice 230 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q230p14 : slice 230 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q230p16 : slice 230 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q230 : exam 230 = true :=
  useSlice 230 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 230 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 230 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q230p0 (mergeSlice 230 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q230p4 q230p6)) (mergeSlice 230 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 230 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q230p9 q230p11) (mergeSlice 230 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q230p14 q230p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q231p0 : slice 231 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q231p4 : slice 231 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q231p6 : slice 231 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q231p9 : slice 231 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q231p11 : slice 231 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q231p14 : slice 231 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q231p16 : slice 231 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q231 : exam 231 = true :=
  useSlice 231 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 231 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 231 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q231p0 (mergeSlice 231 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q231p4 q231p6)) (mergeSlice 231 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 231 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q231p9 q231p11) (mergeSlice 231 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q231p14 q231p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q232p0 : slice 232 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q232p4 : slice 232 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q232p6 : slice 232 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q232p9 : slice 232 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q232p11 : slice 232 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q232p14 : slice 232 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q232p16 : slice 232 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q232 : exam 232 = true :=
  useSlice 232 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 232 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 232 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q232p0 (mergeSlice 232 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q232p4 q232p6)) (mergeSlice 232 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 232 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q232p9 q232p11) (mergeSlice 232 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q232p14 q232p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q233p0 : slice 233 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q233p4 : slice 233 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q233p6 : slice 233 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q233p9 : slice 233 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q233p11 : slice 233 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q233p14 : slice 233 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q233p16 : slice 233 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q233 : exam 233 = true :=
  useSlice 233 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 233 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 233 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q233p0 (mergeSlice 233 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q233p4 q233p6)) (mergeSlice 233 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 233 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q233p9 q233p11) (mergeSlice 233 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q233p14 q233p16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices224 : Window Fits 224 234 :=
  (spanWindow Fits 224 229 234
  (spanWindow Fits 224 226 229
  (spanWindow Fits 224 225 226
  (single Fits 224 q224) (single Fits 225 q225)) (spanWindow Fits 226 227 229
  (single Fits 226 q226) (spanWindow Fits 227 228 229
  (single Fits 227 q227) (single Fits 228 q228)))) (spanWindow Fits 229 231 234
  (spanWindow Fits 229 230 231
  (single Fits 229 q229) (single Fits 230 q230)) (spanWindow Fits 231 232 234
  (single Fits 231 q231) (spanWindow Fits 232 233 234
  (single Fits 232 q232) (single Fits 233 q233)))))
end Crossing
end
