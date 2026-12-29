import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q234p0 : slice 234 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q234p4 : slice 234 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q234p6 : slice 234 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q234p9 : slice 234 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q234p11 : slice 234 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q234p14 : slice 234 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q234p16 : slice 234 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q234 : exam 234 = true :=
  useSlice 234 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 234 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 234 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q234p0 (mergeSlice 234 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q234p4 q234p6)) (mergeSlice 234 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 234 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q234p9 q234p11) (mergeSlice 234 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q234p14 q234p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q235p0 : slice 235 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q235p4 : slice 235 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q235p6 : slice 235 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q235p9 : slice 235 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q235p11 : slice 235 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q235p14 : slice 235 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q235p16 : slice 235 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q235 : exam 235 = true :=
  useSlice 235 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 235 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 235 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q235p0 (mergeSlice 235 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q235p4 q235p6)) (mergeSlice 235 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 235 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q235p9 q235p11) (mergeSlice 235 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q235p14 q235p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q236p0 : slice 236 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q236p4 : slice 236 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q236p6 : slice 236 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q236p9 : slice 236 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q236p11 : slice 236 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q236p14 : slice 236 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q236p16 : slice 236 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q236 : exam 236 = true :=
  useSlice 236 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 236 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 236 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q236p0 (mergeSlice 236 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q236p4 q236p6)) (mergeSlice 236 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 236 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q236p9 q236p11) (mergeSlice 236 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q236p14 q236p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q237p0 : slice 237 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q237p4 : slice 237 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q237p6 : slice 237 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q237p9 : slice 237 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q237p11 : slice 237 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q237p14 : slice 237 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q237p16 : slice 237 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q237 : exam 237 = true :=
  useSlice 237 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 237 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 237 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q237p0 (mergeSlice 237 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q237p4 q237p6)) (mergeSlice 237 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 237 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q237p9 q237p11) (mergeSlice 237 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q237p14 q237p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q238p0 : slice 238 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q238p4 : slice 238 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q238p6 : slice 238 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q238p9 : slice 238 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q238p11 : slice 238 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q238p14 : slice 238 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q238p16 : slice 238 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q238 : exam 238 = true :=
  useSlice 238 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 238 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 238 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q238p0 (mergeSlice 238 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q238p4 q238p6)) (mergeSlice 238 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 238 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q238p9 q238p11) (mergeSlice 238 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q238p14 q238p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q239p0 : slice 239 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q239p4 : slice 239 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q239p6 : slice 239 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q239p9 : slice 239 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q239p11 : slice 239 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q239p14 : slice 239 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q239p16 : slice 239 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q239 : exam 239 = true :=
  useSlice 239 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 239 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 239 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q239p0 (mergeSlice 239 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q239p4 q239p6)) (mergeSlice 239 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 239 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q239p9 q239p11) (mergeSlice 239 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q239p14 q239p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q240p0 : slice 240 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q240p4 : slice 240 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q240p6 : slice 240 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q240p9 : slice 240 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q240p11 : slice 240 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q240p14 : slice 240 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q240p16 : slice 240 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q240 : exam 240 = true :=
  useSlice 240 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 240 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 240 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q240p0 (mergeSlice 240 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q240p4 q240p6)) (mergeSlice 240 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 240 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q240p9 q240p11) (mergeSlice 240 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q240p14 q240p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q241p0 : slice 241 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q241p4 : slice 241 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q241p6 : slice 241 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q241p9 : slice 241 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q241p11 : slice 241 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q241p14 : slice 241 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q241p16 : slice 241 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q241 : exam 241 = true :=
  useSlice 241 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 241 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 241 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q241p0 (mergeSlice 241 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q241p4 q241p6)) (mergeSlice 241 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 241 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q241p9 q241p11) (mergeSlice 241 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q241p14 q241p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q242p0 : slice 242 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q242p4 : slice 242 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q242p6 : slice 242 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q242p9 : slice 242 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q242p11 : slice 242 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q242p14 : slice 242 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q242p16 : slice 242 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q242 : exam 242 = true :=
  useSlice 242 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 242 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 242 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q242p0 (mergeSlice 242 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q242p4 q242p6)) (mergeSlice 242 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 242 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q242p9 q242p11) (mergeSlice 242 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q242p14 q242p16)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q243p0 : slice 243 [30,50,51,56,58,68,72,85] [522,523,524,525] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q243p4 : slice 243 [30,50,51,56,58,68,72,85] [526,527] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q243p6 : slice 243 [30,50,51,56,58,68,72,85] [528,529,530] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q243p9 : slice 243 [30,50,51,56,58,68,72,85] [531,532] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q243p11 : slice 243 [30,50,51,56,58,68,72,85] [533,534,535] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q243p14 : slice 243 [30,50,51,56,58,68,72,85] [536,537] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q243p16 : slice 243 [30,50,51,56,58,68,72,85] [538,539,540] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q243 : exam 243 = true :=
  useSlice 243 30 [50,51,56,58,68,72,85] (by decide +kernel)
    (mergeSlice 243 30 [50,51,56,58,68,72,85] [522,523,524,525,526,527,528,529,530] [531,532,533,534,535,536,537,538,539,540]
    (mergeSlice 243 30 [50,51,56,58,68,72,85] [522,523,524,525] [526,527,528,529,530]
    q243p0 (mergeSlice 243 30 [50,51,56,58,68,72,85] [526,527] [528,529,530]
    q243p4 q243p6)) (mergeSlice 243 30 [50,51,56,58,68,72,85] [531,532,533,534,535] [536,537,538,539,540]
    (mergeSlice 243 30 [50,51,56,58,68,72,85] [531,532] [533,534,535]
    q243p9 q243p11) (mergeSlice 243 30 [50,51,56,58,68,72,85] [536,537] [538,539,540]
    q243p14 q243p16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices234 : Window Fits 234 244 :=
  (spanWindow Fits 234 239 244
  (spanWindow Fits 234 236 239
  (spanWindow Fits 234 235 236
  (single Fits 234 q234) (single Fits 235 q235)) (spanWindow Fits 236 237 239
  (single Fits 236 q236) (spanWindow Fits 237 238 239
  (single Fits 237 q237) (single Fits 238 q238)))) (spanWindow Fits 239 241 244
  (spanWindow Fits 239 240 241
  (single Fits 239 q239) (single Fits 240 q240)) (spanWindow Fits 241 242 244
  (single Fits 241 q241) (spanWindow Fits 242 243 244
  (single Fits 242 q242) (single Fits 243 q243)))))
end Crossing
end
