import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q244p0 : slice 244 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q244p4 : slice 244 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q244p6 : slice 244 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q244p9 : slice 244 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q244p11 : slice 244 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q244p14 : slice 244 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q244p16 : slice 244 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q244 : exam 244 = true :=
  useSlice 244 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 244 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 244 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q244p0 (mergeSlice 244 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q244p4 q244p6)) (mergeSlice 244 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 244 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q244p9 q244p11) (mergeSlice 244 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q244p14 q244p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q245p0 : slice 245 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q245p4 : slice 245 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q245p6 : slice 245 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q245p9 : slice 245 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q245p11 : slice 245 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q245p14 : slice 245 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q245p16 : slice 245 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q245 : exam 245 = true :=
  useSlice 245 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 245 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 245 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q245p0 (mergeSlice 245 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q245p4 q245p6)) (mergeSlice 245 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 245 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q245p9 q245p11) (mergeSlice 245 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q245p14 q245p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q246p0 : slice 246 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q246p4 : slice 246 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q246p6 : slice 246 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q246p9 : slice 246 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q246p11 : slice 246 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q246p14 : slice 246 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q246p16 : slice 246 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q246 : exam 246 = true :=
  useSlice 246 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 246 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 246 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q246p0 (mergeSlice 246 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q246p4 q246p6)) (mergeSlice 246 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 246 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q246p9 q246p11) (mergeSlice 246 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q246p14 q246p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q247p0 : slice 247 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q247p4 : slice 247 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q247p6 : slice 247 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q247p9 : slice 247 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q247p11 : slice 247 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q247p14 : slice 247 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q247p16 : slice 247 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q247 : exam 247 = true :=
  useSlice 247 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 247 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 247 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q247p0 (mergeSlice 247 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q247p4 q247p6)) (mergeSlice 247 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 247 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q247p9 q247p11) (mergeSlice 247 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q247p14 q247p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q248p0 : slice 248 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q248p4 : slice 248 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q248p6 : slice 248 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q248p9 : slice 248 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q248p11 : slice 248 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q248p14 : slice 248 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q248p16 : slice 248 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q248 : exam 248 = true :=
  useSlice 248 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 248 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 248 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q248p0 (mergeSlice 248 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q248p4 q248p6)) (mergeSlice 248 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 248 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q248p9 q248p11) (mergeSlice 248 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q248p14 q248p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q249p0 : slice 249 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q249p4 : slice 249 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q249p6 : slice 249 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q249p9 : slice 249 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q249p11 : slice 249 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q249p14 : slice 249 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q249p16 : slice 249 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q249 : exam 249 = true :=
  useSlice 249 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 249 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 249 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q249p0 (mergeSlice 249 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q249p4 q249p6)) (mergeSlice 249 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 249 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q249p9 q249p11) (mergeSlice 249 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q249p14 q249p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q250p0 : slice 250 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q250p4 : slice 250 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q250p6 : slice 250 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q250p9 : slice 250 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q250p11 : slice 250 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q250p14 : slice 250 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q250p16 : slice 250 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q250 : exam 250 = true :=
  useSlice 250 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 250 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 250 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q250p0 (mergeSlice 250 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q250p4 q250p6)) (mergeSlice 250 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 250 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q250p9 q250p11) (mergeSlice 250 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q250p14 q250p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q251p0 : slice 251 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q251p4 : slice 251 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q251p6 : slice 251 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q251p9 : slice 251 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q251p11 : slice 251 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q251p14 : slice 251 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q251p16 : slice 251 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q251 : exam 251 = true :=
  useSlice 251 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 251 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 251 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q251p0 (mergeSlice 251 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q251p4 q251p6)) (mergeSlice 251 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 251 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q251p9 q251p11) (mergeSlice 251 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q251p14 q251p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q252p0 : slice 252 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q252p4 : slice 252 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q252p6 : slice 252 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q252p9 : slice 252 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q252p11 : slice 252 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q252p14 : slice 252 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q252p16 : slice 252 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q252 : exam 252 = true :=
  useSlice 252 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 252 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 252 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q252p0 (mergeSlice 252 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q252p4 q252p6)) (mergeSlice 252 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 252 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q252p9 q252p11) (mergeSlice 252 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q252p14 q252p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q253p0 : slice 253 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q253p4 : slice 253 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q253p6 : slice 253 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q253p9 : slice 253 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q253p11 : slice 253 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q253p14 : slice 253 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q253p16 : slice 253 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q253 : exam 253 = true :=
  useSlice 253 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 253 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 253 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q253p0 (mergeSlice 253 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q253p4 q253p6)) (mergeSlice 253 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 253 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q253p9 q253p11) (mergeSlice 253 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q253p14 q253p16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices244 : Window Fits 244 254 :=
  (spanWindow Fits 244 249 254
  (spanWindow Fits 244 246 249
  (spanWindow Fits 244 245 246
  (single Fits 244 q244) (single Fits 245 q245)) (spanWindow Fits 246 247 249
  (single Fits 246 q246) (spanWindow Fits 247 248 249
  (single Fits 247 q247) (single Fits 248 q248)))) (spanWindow Fits 249 251 254
  (spanWindow Fits 249 250 251
  (single Fits 249 q249) (single Fits 250 q250)) (spanWindow Fits 251 252 254
  (single Fits 251 q251) (spanWindow Fits 252 253 254
  (single Fits 252 q252) (single Fits 253 q253)))))
end Crossing
end
