import Conjectures.TriangleLogSaving.Ph05.PH5TwoBackup

namespace F.PH5Support.Two.Rescue

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_0 : Covers 0 0 768 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_768 : Covers 0 768 1536 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_1536 : Covers 0 1536 2304 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_2304 : Covers 0 2304 3072 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_3072 : Covers 0 3072 3840 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_3840 : Covers 0 3840 4608 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_4608 : Covers 0 4608 5376 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_5376 : Covers 0 5376 6144 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk0_6144 : Covers 0 6144 6618 := by
  apply chunk
  decide +kernel

theorem checked0 : Covers 0 0 6618 :=
  join (join (join (join (join (join (join (join (chunk0_0) chunk0_768) chunk0_1536) chunk0_2304) chunk0_3072) chunk0_3840) chunk0_4608) chunk0_5376) chunk0_6144

end F.PH5Support.Two.Rescue

namespace F.PH5Support.Two.Rescue

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_0 : Covers 1 0 768 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_768 : Covers 1 768 1536 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_1536 : Covers 1 1536 2304 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_2304 : Covers 1 2304 3072 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_3072 : Covers 1 3072 3840 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_3840 : Covers 1 3840 4608 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_4608 : Covers 1 4608 5376 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_5376 : Covers 1 5376 6144 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk1_6144 : Covers 1 6144 6570 := by
  apply chunk
  decide +kernel

theorem checked1 : Covers 1 0 6570 :=
  join (join (join (join (join (join (join (join (chunk1_0) chunk1_768) chunk1_1536) chunk1_2304) chunk1_3072) chunk1_3840) chunk1_4608) chunk1_5376) chunk1_6144

end F.PH5Support.Two.Rescue
