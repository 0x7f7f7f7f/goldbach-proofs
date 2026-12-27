import Conjectures.TriangleLogSaving.Ph05.PH5FFFBase

namespace F.PH5Support.Batch.FFF



set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_20 : Valid sheet4 4 20 56 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_56 : Valid sheet4 4 56 92 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_92 : Valid sheet4 4 92 128 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_128 : Valid sheet4 4 128 164 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_164 : Valid sheet4 4 164 200 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_200 : Valid sheet4 4 200 236 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_236 : Valid sheet4 4 236 272 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_272 : Valid sheet4 4 272 308 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4_308 : Valid sheet4 4 308 327 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem valid4 : Valid sheet4 4 0 327 :=
  (Valid.join (Valid.join (Valid.join firstChecks valid4_20) (Valid.join valid4_56 (Valid.join valid4_92 valid4_128))) (Valid.join (Valid.join valid4_164 valid4_200) (Valid.join valid4_236 (Valid.join valid4_272 valid4_308))))

end F.PH5Support.Batch.FFF
